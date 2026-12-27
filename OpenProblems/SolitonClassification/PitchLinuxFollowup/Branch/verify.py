"""Recheck the three branch conclusions with Lean and the original public objects."""
import argparse
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json,os,subprocess,time,re,shutil
if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")
cli=argparse.ArgumentParser(description=__doc__)
for key in ['assembly','pitch','batch-lib','core-lib','out']:
    cli.add_argument('--'+key,type=Path,required=True)
cli.add_argument('--lean',default='lean')
cli.add_argument('--overlay',type=Path,action='append',default=[])
args=cli.parse_args()
executable=shutil.which(args.lean)
if not executable:
    raise SystemExit('Lean not found')
args.lean=str(Path(executable).resolve())
version=subprocess.check_output([args.lean,'--version'],text=True)
if 'version 4.33.1' not in version:
    raise SystemExit('Expected Lean 4.33.1')
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
home=here.parents[1]
pool=args.batch_lib.resolve()
core=args.core_lib.resolve()
archive=args.assembly
pitch=args.pitch
def save(p,b):
    if p.exists() and p.read_bytes()==b:return
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_bytes(b)
def write(p,obj):save(p,(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode())
def read(p):return json.loads(p.read_bytes())
def sha(p):
    with p.open('rb') as f:
        import hashlib
        return hashlib.file_digest(f,'sha256').hexdigest()
def mod(n,suf='.olean'):
    assert re.fullmatch(r'SolitonClassification(?:\.[A-Za-z0-9_]+)+',n),n
    return Path(*n.split('.')).with_suffix(suf)
def prepare():
    clip='3453ef48ccf0985de7084a85d29b7363b443bba7ae1e4c91b169e273fcf77f5e'
    assert sha(archive)==clip
    prev=read(here/'Prior.json')
    assert sha(pitch)==prev['archive_sha256']=='be7770634899e69c0914b205efcabd121a4f4cd17a018f1d104ab95eeffd2628'
    paths={}
    with ZipFile(archive) as z:
        def arch(n,h):
            b=z.read('assembly/'+n+'.json')
            assert sha256(b).hexdigest()==h,n
            return json.loads(b)
        root=arch('assembly_report',prev['result']['q2_report_sha256'])
        plan=arch('run_manifest',root['run_manifest_sha256'])
        heads=arch('validation_after/public_input_index',plan['public_index_sha256'])['modules']
        graph=arch('validation_after/execution_plan',plan['execution_plan_sha256'])['graph']
        jobs=arch('compiled/compile_report',root['sequence_report_sha256'])['modules']
        assert root['full_certificate_proved'] and len(jobs)==502 and len(heads)==11885
        for n,r in heads.items():
            p=(pool if r['origin']['kind']=='checked_shard' else core)/mod(n)
            assert p.stat().st_size==r['bytes'] and sha(p)==r['sha256'],n
            paths[n]=p
        for row in jobs:
            n=row['name']
            f=mod(n)
            p=out/'primaries'/f
            b=z.read('assembly/compiled/checked/'+f.as_posix())
            assert not row['exit_code'] and n not in paths and sha256(b).hexdigest()==row['artifacts']['']['sha256']
            save(p,b)
            paths[n]=p
        assert set(graph)==set(paths)
    with ZipFile(pitch) as z:
        for row in prev['report']['modules']:
            n=row['module']
            f=mod(n)
            b=z.read('pitch/suffix/checked/'+f.as_posix())
            assert sha256(b).hexdigest()==row['object_sha256']
            save(out/'primaries'/f,b)
            src=(home/'PitchLinuxFollowup/sources'/f.with_suffix('.lean')).read_bytes()
            assert sha256(src).hexdigest()==row['source_sha256']
            graph[n]=re.findall(r'^import (SolitonClassification\.[\w.]+)',src.decode(),re.M)
            paths[n]=out/'primaries'/f
    write(out/'map.json',dict(paths={n:str(p) for n,p in paths.items()},graph=graph))
    print('Verified',len(paths),'public artifacts of the two completed jobs',flush=True)
def compile_one(name,body):
    info=read(out/'map.json')
    paths=info['paths']
    graph=info['graph']
    imports=re.findall(r'^public import (SolitonClassification\.[\w.]+)',body,re.M)
    todo=list(imports)
    deps=set()
    while todo:
        n=todo.pop()
        if n in deps:continue
        deps.add(n)
        todo.extend(graph[n])
    arts={n:[[paths[n]],[]]for n in sorted(deps)}
    for base in args.overlay:
        base=base.resolve()
        for p in base.rglob('*.olean'):
            n='.'.join(p.relative_to(base).with_suffix('').parts)
            if not n.startswith('Mathlib.'):continue
            cp=[p,p.with_suffix('.olean.server'),p.with_suffix('.olean.private')]
            ir=[p.with_suffix('.ir.sig'),p.with_suffix('.ir')]
            arts[n]=[[str(x) for x in g if x.exists()]for g in (cp,ir)]
    setup=out/(name+'.json')
    write(setup,dict(name=name,isModule=True,package=None,plugins=[],dynlibs=[],options={},importArts=arts))
    obj=out/'checked'/mod(name)
    src=mod(name,'.lean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    save(out/src,body.encode())
    t=time.monotonic()
    print('Lean',name,len(deps),'public dependencies',flush=True)
    res=subprocess.run([args.lean,'--setup',str(setup),'-j','1','-M','7400','-o',str(obj),str(src)],cwd=out,
        env=os.environ.copy(),capture_output=True)
    logs=res.stdout+res.stderr
    save(out/(name+'.log'),logs)
    print(res.returncode,round(time.monotonic()-t,2),logs.decode('utf8','replace')[:1456],flush=True)
    if res.returncode or re.search(rb'error:|warning:|sorryAx|native_decide.ax',logs):raise SystemExit(1)
    paths[name]=str(obj)
    graph[name]=imports
    write(out/'map.json',info)
    return dict(module=name,dependencies=len(deps),source_sha256=sha(out/src),object_sha256=sha(obj),
        log_sha256=sha(out/(name+'.log')),exit=0)

def expose(raw):
    names=re.findall(r'^import (\S+)',raw,re.M)
    assert names and raw.startswith('import ')
    head=''.join('import '+s+'\n'for s in names)
    assert raw.startswith(head)
    return 'module\n\n'+head.replace('import ','public import ')+'\n@[expose] public section\n'+raw[len(head):]
prepare()
f=out/'summary.json'
rows=[]
proofs=['Density','Cost','Annulus']
for rec in [v for key in proofs for v in read(here/(key+'.json'))['modules']]:
    x=rec['module'].rsplit('.',1)[-1]
    root=here if x.startswith('Concrete') else home/'SolitonClassification/Branch'
    raw=(root/(x+'.lean')).read_bytes().decode('utf-8')
    assert sha256(raw.encode()).hexdigest()==rec['original_source_sha256']
    if x.startswith('Concrete'):
        n='SolitonClassification.Rotating.'+x
        b=raw
    else:
        n='SolitonClassification.Branch.'+x
        b=expose(raw)
    assert n==rec['module'] and sha256(b.encode()).hexdigest()==rec['source_sha256']
    entry=compile_one(n,b)
    log=(out/(n+'.log')).read_text('utf-8')
    assert raw.count('#print axioms')==log.count('depends on axioms:')
    for val in re.findall(r'depends on axioms: \[([^\]]+)\]',log):
        assert set(re.split(r',\s*',val))<={'propext','Classical.choice','Quot.sound'},val
    entry['original_source_sha256']=sha256(raw.encode()).hexdigest()
    entry['log']=log
    rows.append(entry)
write(f,dict(lean='4.33.1',q2=44650976356,prior_pitch=44657378217,verified_pool=12390,modules=rows))
