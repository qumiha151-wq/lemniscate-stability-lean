"""Reconstruct all new full-precision inputs starting with the already published integrated angular path."""
from pathlib import Path
from hashlib import sha256
import argparse,os,json,subprocess,sys,shutil,tempfile
ROOT=Path(__file__).resolve().parent
TAG='correct_early'
GROUPS=('radau_tight_slabs','correct_early_slabs','riccati_path_witnesses')
def hashfile(p):
    return sha256(p.read_bytes()).hexdigest()
def build_native(dir,cc):
    flags=['-O2','-fno-fast-math','-ffp-contract=off','-shared']
    if os.name!='nt':flags+=['-fPIC']
    sources=[('dd_closure_kernel.c','dd_spectral.dll'),('dd_spectral.c','dd_defect.dll'),
             ('dd_corrector.c','dd_corrector.dll'),('riccati_step.c','riccati_step.dll')]
    out=[]
    for source,binary in sources:
        subprocess.run([cc,*flags,source,'-o',binary],cwd=dir,check=True)
        if binary in ('dd_defect.dll','dd_corrector.dll'):
            out.append(dict(source=source,source_sha256=hashfile(dir/source),include_sha256=hashfile(dir/'dd_spectral.c'),
                            binary=binary,binary_sha256=hashfile(dir/binary)))
    report=dict(fresh_local_build=True,flags=flags,compiler=subprocess.check_output([cc,'--version'],text=True),records=out)
    (dir/'kernel_provenance.json').write_text(json.dumps(report,indent=2))

def run(a):
    if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
    inputs=a.published.resolve();stage=a.work.resolve();stage.mkdir(exist_ok=True,parents=True)
    if stage==ROOT or stage==inputs:raise ValueError('Use a separate working directory.')
    def cmd(*x):subprocess.run([sys.executable,*map(str,x)],cwd=stage,check=True)
    cmd(inputs/'restore.py','--to',stage)
    for file in ROOT.iterdir():
        if file.is_file() and file.suffix in ('.c','.py') and file.name!='rebuild_from_published.py':
            shutil.copyfile(file,stage/file.name)
    for name in ('trajectory.py','exact_lift.json','center_path.json'):
        shutil.copyfile(inputs/name,stage/name)
    shutil.copyfile(ROOT/'riccati_schedule.json',stage/'riccati_schedule.json')
    build_native(stage,a.cc)
    stop=a.prefix_smoke if a.prefix_smoke is not None else 227
    assert 1<=stop<=227
    cmd('rebuild_riccati.py','--stop',stop)
    cmd('radau_full.py','cheb_adapt','radau_tight','--factor',1.55,'--degree',12,'--sub',2,'--stop',stop)
    cmd('radau_corrector.py',TAG,'--degree',16,'--extension',1.15,'--stop',stop)
    matches={}
    for group in GROUPS:
        hashes=json.loads((ROOT/(group+'_sha256.json')).read_bytes())
        matches[group]=sum(hashfile(stage/group/('s%03d.npz'%i))==hashes[i] for i in range(stop))
    print('Original archive byte matches',matches,'out of',stop,flush=True)
    if a.require_frozen_bytes:assert all(n==stop for n in matches.values())
    if a.prefix_smoke is not None:
        print('Prefix construction complete. Full-time separation requires a full run.',flush=True)
        return
    # Every candidate is certified afresh. A floating-library difference
    # in the proposal may change file bytes while preserving all the strict tests.
    for name in ('riccati_certified','closure_nodes','dd_all','curvature_caps',TAG+'_source'):
        (stage/(name+'.json')).unlink(missing_ok=True)
    cmd('certify_riccati.py','cheb_adapt','riccati_path','riccati_certified')
    cmd('certify_closure_nodes.py','radau_tight','closure_nodes')
    cmd('certify_dd_radau.py','cheb_adapt','radau_tight','dd_all')
    cmd('transport_bounds.py','radau_tight','cheb_adapt','riccati_certified','transport_complete')
    for s in ('geometric_load','physical_tube','reduced_tube','curvature_caps','jacobi_smoothing'):
        cmd(s+'.py')
    if a.integer:cmd('integer_source.py',TAG,TAG+'_source')
    else:cmd('certify_corrected_dd.py',TAG)
    cmd('corrected_geometry.py',TAG)
    cmd('unforced_tube.py',TAG)
    cmd('extract_rebuilt_section.py',stage,'--old-lift',stage/'exact_lift.json','--output',stage/'terminal_section.json')
    cmd('corrected_endpoint.py',TAG,'--section',stage/'terminal_section.json')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--published',type=Path,default=ROOT.parent/'AngularTrajectoryResidual')
    p.add_argument('--work',type=Path,default=ROOT/'rebuild');p.add_argument('--cc',default='clang')
    p.add_argument('--prefix-smoke',type=int);p.add_argument('--require-frozen-bytes',action='store_true')
    p.add_argument('--integer',action='store_true');run(p.parse_args())
