"""Compile and replay the finite checks in an isolated temporary directory.

Use Python 3 with python-flint 0.9.0, Clang with vector extensions, and a CPU supporting
x86-64-v3. Neither sources nor saved reference outputs are overwritten.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import check_output,run
from tempfile import TemporaryDirectory
import sys,shutil

root=Path(__file__).resolve().parent
def execute(cwd,*args):
    p=check_output(args,cwd=cwd,text=True)
    print(p,end='',flush=True)
    return p

def lines(p):
    return p.read_text(encoding="utf-8").splitlines()

def build(cwd,name):
    out=cwd/(name+'.exe' if sys.platform=='win32' else name)
    cmd=[args.cc,'-'+args.opt,'-ffp-contract=off','-march=x86-64-v3']
    if 'leanc' in Path(args.cc).name:
        cmd.append('-DLEANCC')
    cmd.append(name+'.c')
    if sys.platform!='win32':
        cmd.append('-lm')
    run(cmd+['-o',str(out)],cwd=cwd,check=True)
    return str(out.resolve())

def check(d):
    py=sys.executable
    for name in ('Length','Catalogue','Mirror','ThirdLevel','Transition','Words','Cyclic','Tube','Bands','Circular'):
        src=root/name
        dst=d/name
        dst.mkdir()
        for f in src.iterdir():
            if f.suffix in ('.c','.h','.py','.json'):
                shutil.copyfile(f,dst/f.name)
    execute(d/'Circular',py,'-B','excursions.py')
    sub=d/'Circular'
    execute(sub,py,'-B','launch.py')
    data=execute(sub,build(sub,'height'))
    if data.splitlines()!=lines(root/'Circular'/'height.txt'):
        raise ValueError('Angular coverage or first return cost differs from reference')
    execute(sub,py,'-B','rotate.py',build(sub,'rotation'),str(args.jobs))
    if lines(sub/'rotation.txt')!=lines(root/'Circular'/'rotation.txt'):
        raise ValueError('Uniform rotation certificate differs from reference')
    execute(sub,py,'-B','switches.py',build(sub,'oneflip'),build(sub,'threeflip'),
            build(sub,'fiveflip'),str(args.jobs),'--reuse')
    if lines(sub/'switches.txt')!=lines(root/'Circular'/'switches.txt'):
        raise ValueError('Opposite ends certificate differs from reference')
    execute(d/'Circular',py,'-B','scatter.py')
    execute(d/'Circular',py,'-B','residues.py')
    execute(d/'Circular',py,'-B','twist.py')
    execute(d/'Length',py,'-B','oscillator.py')
    sub=d/'Length'
    shutil.copyfile(root/'Length'/'flux_weights.txt',sub/'flux_weights.txt')
    execute(sub,py,'-B','flux.py',build(sub,'flux'),str(args.jobs))
    if lines(sub/'flux.txt')!=lines(root/'Length'/'flux.txt'):
        raise ValueError('One and three crossing certificates differ from reference')
    execute(d/'Catalogue',py,'-B','catalogue.py')
    execute(d/'Catalogue',py,'-B','window.py')
    execute(d/'Mirror',py,'-B','cone.py')
    execute(d/'Mirror',py,'-B','frozen_cubic.py')
    sub=d/'Transition'
    data=execute(sub,py,'-B','replay.py',build(sub,'frozen'))
    if data.splitlines()[1:]!=lines(root/'Transition'/'frozen.txt'):
        raise ValueError('Frozen-passage summary differs from reference')
    sub=d/'Words'
    execute(sub,py,'-B','tails.py')
    execute(sub,py,'-B','checks.py',build(sub,'words'),str(args.jobs),'words.txt')
    if lines(sub/'words.txt')!=lines(root/'Words'/'words.txt'):
        raise ValueError('Word check differs from reference')
    sub=d/'Cyclic'
    execute(sub,py,'-B','jets.py')
    data=execute(sub,build(sub,'cyclic'))
    if data.splitlines()!=lines(root/'Cyclic'/'cyclic.txt'):
        raise ValueError('Cyclic face check differs from reference')
    execute(sub,py,'-B','star_tail.py')
    data=execute(sub,build(sub,'star'))
    if data.splitlines()!=lines(root/'Cyclic'/'star.txt'):
        raise ValueError('Frozen derivative check differs from reference')
    sub=d/'Tube'
    data=execute(sub,py,'-B','verify.py',str(args.jobs))
    if data.splitlines()!=lines(root/'Tube'/'report.txt'):
        raise ValueError('Support return check differs from reference')
    sub=d/'ThirdLevel'
    data=execute(sub,py,'-B','fourier.py')
    if data.splitlines()!=lines(root/'ThirdLevel'/'fourier.txt'):
        raise ValueError('Fourier interval tree differs from reference')
    data=execute(sub,py,'-B','replay.py',build(sub,'verify'),str(args.jobs))
    if lines(sub/'cells.txt')!=lines(root/'ThirdLevel'/'cells.txt'):
        raise ValueError('Cell check differs from reference')
    if data.splitlines()[:-1]!=lines(root/'ThirdLevel'/'report.txt')[:-1]:
        raise ValueError('Global exclusion summary differs from reference')
    sub=d/'Bands'
    branch=build(sub,'branch')
    data=execute(sub,py,'-B','branches.py',branch,str(args.jobs))
    if data.splitlines()!=lines(root/'Bands'/'branches.txt'):
        raise ValueError('Support branches differ from reference')
    data=execute(sub,py,'-B','endpoints.py',branch)
    if data.splitlines()!=lines(root/'Bands'/'endpoints.txt'):
        raise ValueError('Fine endpoint enclosures differ from reference')
    data=''.join(execute(sub,py,'-B','count.py',*args1)
                 for args1 in (('--check',),('--gaps',),()))
    if data.splitlines()!=lines(root/'Bands'/'count.txt'):
        raise ValueError('Counts differ from reference')
    data=execute(sub,py,'-B','global.py',build(sub,'sector'),str(args.jobs))
    if lines(sub/'cells.txt')!=lines(root/'Bands'/'cells.txt'):
        raise ValueError('Support cells differ from reference')
    if data.splitlines()[:-1]!=lines(root/'Bands'/'global.txt')[:-1]:
        raise ValueError('Support exclusion differs from reference')
    print('Every finite verification completed and all reference tables agree.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    parser=ArgumentParser()
    parser.add_argument('--cc',default='clang')
    parser.add_argument('--opt',choices=['O2','O3'],default='O3')
    parser.add_argument('--jobs',type=int,default=4)
    args=parser.parse_args()
    with TemporaryDirectory(prefix='five-questions-') as tmp:
        check(Path(tmp))
