"""Stage immutable witnesses, assemble all independent integer residuals, and rerun their geometric comparison."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import argparse,json,os,shutil,subprocess,sys

ROOT=Path(__file__).resolve().parent
STAGE=ROOT.parent/'migration_integer_full'
PARTS=[(0,25),(25,50),(50,227)]

def stage(original):
    if original.resolve()==STAGE:
        raise ValueError('The independent working directory must differ from the frozen directory.')
    manifest=json.loads((original/'manifest.json').read_bytes())
    STAGE.mkdir(exist_ok=True)
    for row in manifest['files']:
        src=original/row['path'];dest=STAGE/row['path'];dest.parent.mkdir(exist_ok=True,parents=True)
        if dest.exists():continue
        if src.suffix in ('.npz','.dll'):
            try:os.link(src,dest)
            except OSError:shutil.copyfile(src,dest)
        else:
            shutil.copyfile(src,dest)
    for row in manifest['files']:
        p=STAGE/row['path']
        if p.stat().st_size!=row['bytes'] or sha256(p.read_bytes()).hexdigest()!=row['sha256']:
            raise ValueError('Invalid staged input '+row['path'])
    shutil.copyfile(original/'manifest.json',STAGE/'frozen_manifest.json')
    print('Authenticated',len(manifest['files']),'immutable inputs in',STAGE)

def finish(transcript=None,resume_geometry=False):
    if (STAGE/'manifest.json').is_file() and not (STAGE/'frozen_manifest.json').is_file():
        raise ValueError('Stage a working copy before invoking the geometric replay.')
    allrows=[]
    ranges=PARTS if transcript is None else [(0,227)]
    for lo,hi in ranges:
        name=transcript or (STAGE/('independent_integer_%d_%d.json'%(lo,hi)))
        record=json.loads(name.read_bytes());rr=record['rows']
        assert len(rr)==hi-lo and record['start']==lo and record['bits']==168
        for i,row in enumerate(rr,lo):
            assert i==row['i'] and len(row['sub'])==2
            for key,group in [('high_sha256','radau_tight_slabs'),('low_sha256','correct_early_slabs')]:
                assert sha256((STAGE/group/('s%03d.npz'%i)).read_bytes()).hexdigest()==row[key]
        allrows.extend(rr)
    frozen=json.loads((STAGE/'correct_early_source.json').read_bytes())['rows']
    assert len(frozen)==len(allrows)==227
    compared=0;worst=0.
    for a,b in zip(allrows,frozen):
        assert a['i']==b['i'] and len(a['sub'])==len(b['sub'])
        for exact,dd in zip(a['sub'],b['sub']):
            assert exact['p']==dd['p'] and exact['K']==dd['K']
            assert len(exact['bands'])==len(dd['bands'])
            for one,two in zip(exact['bands'],dd['bands']):
                assert (one['low'],one['high'])==(two['low'],two['high'])
                # Both reports contain upward-inflated RMS observations.
                # Use the native DD absolute arithmetic envelope plus the
                # explicit fixed-point envelope and binary64 output guards.
                gap=abs(one['rms']-two['rms_upper'])
                allowance=dd['roundoff']+exact['roundoff']+2e-7*max(one['rms'],two['rms_upper'])+1e-149
                assert gap<=allowance
                worst=max(worst,gap/allowance);compared+=1
    dest=STAGE/'correct_early_source_integer.json'
    dest.write_bytes((json.dumps(dict(start=0,bits=168,rows=allrows),indent=2)+'\n').encode())
    def run(*args):
        subprocess.run([sys.executable,*args],cwd=STAGE,check=True)
    initial_tables=('transport_complete','geometric_load','physical_tube','reduced_tube','curvature_caps')
    if resume_geometry:
        trusted={x['path']:x['sha256'] for x in json.loads((STAGE/'frozen_manifest.json').read_bytes())['files']}
        for name in initial_tables:
            file=name+'.json'
            assert sha256((STAGE/file).read_bytes()).hexdigest()==trusted[file]
    else:
        for name in initial_tables:
            (STAGE/(name+'.json')).unlink(missing_ok=True)
        run('transport_bounds.py','radau_tight','cheb_adapt','riccati_certified','transport_complete')
        for name in ('geometric_load','physical_tube','reduced_tube'):
            run(name+'.py')
        # The original cap checker checkpoints after every pair. FLINT or
        # NumPy can exhaust a long-lived process's native workspace under
        # memory pressure even after many completed pairs have been saved.
        cap_file=STAGE/'curvature_caps.json';stalls=0
        while True:
            before=len(json.loads(cap_file.read_bytes())['rows']) if cap_file.exists() else 0
            p=subprocess.run([sys.executable,'curvature_caps.py'],cwd=STAGE,capture_output=True)
            sys.stdout.buffer.write(p.stdout+p.stderr);sys.stdout.buffer.flush()
            if p.returncode==0:break
            msg=(p.stdout+p.stderr).lower()
            if b'allocate' not in msg and b'memoryerror' not in msg:raise RuntimeError('Curvature cap replay failed.')
            after=len(json.loads(cap_file.read_bytes())['rows']) if cap_file.exists() else 0
            stalls=0 if after>before else stalls+1
            if stalls>=3:raise RuntimeError('Curvature cap replay could not advance its checkpoint.')
    (STAGE/'jacobi_smoothing.json').unlink(missing_ok=True)
    run('jacobi_smoothing.py')
    run('corrected_geometry.py','correct_early','--source','correct_early_source_integer')
    run('unforced_tube.py','correct_early')
    run('corrected_endpoint.py','correct_early','--section','terminal_section.json')
    endpoint_src=ROOT if (ROOT/'integer_endpoint_profile.py').exists() else ROOT.parent/'EndpointQuadrature'
    run(str(endpoint_src/'integer_endpoint_profile.py'),str(STAGE),str(STAGE/'integer_endpoint_profile.json'))
    run(str(endpoint_src/'integer_endpoint_separation.py'),str(STAGE),str(STAGE/'integer_endpoint_profile.json'),
        str(STAGE/'independent_integer_separation.json'))
    outcome=json.loads((STAGE/'correct_early_endpoint.json').read_bytes())
    separate=json.loads((STAGE/'independent_integer_separation.json').read_bytes())
    assert outcome['all_454_pass'] and outcome['true_gap_lower']>0
    from flint import arb,ctx
    ctx.prec=180
    base=json.loads((STAGE/'cheb_adapt.json').read_bytes())
    layout=json.loads((STAGE/'radau_tight.json').read_bytes())['rows']
    geometry=json.loads((STAGE/'correct_early_geometry.json').read_bytes())['rows']
    widths=[Fraction(base['knots'][r['i']+1]-base['knots'][r['i']],base['time_scale'])*
            (Fraction(*s['end'])-Fraction(*s['begin'])) for r in layout for s in r['sub']]
    records=[s for r in allrows for s in r['sub']]
    assert len(widths)==len(records)==len(geometry)==454
    assert all(0<h<1 and h.denominator<=2**84 for h in widths)
    assert all(z['range_bound']<1e35 for z in geometry)
    assert all(s['p']==16 and s['K']<=7328 and 0<s['roundoff']<1 for s in records)
    assert all(arb.legendre_p_root(81,k,True)[1]/2>arb(2)**-20 for k in range(81))
    results={}
    for n in ('correct_early_source_integer','correct_early_geometry','correct_early_unforced_tube','correct_early_endpoint',
              'integer_endpoint_profile','independent_integer_separation'):
        results[n]=sha256((STAGE/(n+'.json')).read_bytes()).hexdigest()
    result=dict(integer_subintervals=454,bits=168,frequency_bands_compared=compared,
                maximum_band_difference_fraction=worst,output_sha256=results,endpoint=outcome,
                independent_endpoint=separate,arithmetic_ranges=dict(time_degree=16,max_spatial_cutoff=7328,
                max_duration_denominator_power=84,gauss_weights_above_power=-20,
                finite_input_wiener_majorants_below='1e35'))
    (STAGE/'independent_integer_full_manifest.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
    print(json.dumps(result))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('command',choices=('stage','finish'))
    p.add_argument('--frozen',type=Path,default=ROOT/'unforced_release')
    p.add_argument('--stage',type=Path,default=STAGE)
    p.add_argument('--transcript',type=Path,help='already decoded 227-pair exact transcript')
    p.add_argument('--resume-geometry',action='store_true',help='reuse the five completed common tables after authentication against the frozen manifest')
    a=p.parse_args();STAGE=a.stage.resolve()
    if not __debug__:raise ValueError('Python assertions must be enabled.')
    if a.command=='stage':stage(a.frozen.resolve())
    else:finish(a.transcript,a.resume_geometry)
