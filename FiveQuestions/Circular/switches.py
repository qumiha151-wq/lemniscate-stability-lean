"""Check all shooting cells for opposite circular ends with one change,
nonnegative outward speed and three changes, and the two necessary
reverse rates for a pair with six changes.
Use the same directory as the three executables. Without --reuse all charts
are recomputed. The integrated replay has already built rays.bin.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
from argparse import ArgumentParser
from rays import prepare

def tasks():
    for m in list(range(64))+list(range(96,224)):
        if m in (45,46):
            yield (1,m,16,45)
            for a in range(45,50):
                yield (1,m,a,a+1)
            yield (1,m,50,67)
        else:
            yield (1,m,16,67)
    for m in list(range(64,96))+list(range(224,352)):
        yield (2,m,0,51)
    for a in (26,27):
        yield (3,71,a,a+1)

    yield (4,56,0,51)
    yield (5,81,0,51)

def compute(first,third,fifth,jobs):
    def one(t):
        test,m,a,b=t
        extra=[1] if test==3 else []
        exe=first if test==1 else fifth if test==5 else third
        v=check_output([exe,*map(str,(m,a,b)),*map(str,extra)],text=True).strip()
        data=list(map(int,v.split()))
        assert len(data)==(8 if test==1 else 10) and data[:3]==[m,a,b]
        double=(test==1 and m in (45,46) and 45<=a<50)
        assert data[3]==2*data[4]-(b-a)*(2 if double else 1)
        return [test]+data+([0,0] if test==1 else [])
    corners=check_output([first],text=True).strip()
    assert corners=='corners and slope verified'
    third_corners=check_output([third],text=True).strip()
    assert third_corners=='corners, three zeros and slope verified'
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        values=list(pool.map(one,tasks()))
    with Path('switches.txt').open('w',encoding='ascii',newline='\n') as f:
        print(corners,file=f)
        print(third_corners,file=f)
        print('test patch from to nodes leaves depth steps last splits height',file=f)
        for t in values: print(*t,file=f)
    print(corners)
    print(third_corners)
    print('test blocks leaves ODE_steps extra_splits depth split_depth')
    for i in range(1,6):
        v=[r for r in values if r[0]==i]
        print(i,len(v),*[sum(r[j] for r in v) for j in (5,7,9)],
              *[max(r[j] for r in v) for j in (6,10)],flush=True)

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('first')
    parser.add_argument('third')
    parser.add_argument('fifth')
    parser.add_argument('jobs',type=int)
    parser.add_argument('--reuse',action='store_true',help='use rays.bin from a fresh run of rotate.py')
    args=parser.parse_args()
    if not args.reuse:prepare('rays.bin',args.jobs)
    prepare('plus.bin',args.jobs,True)
    compute(str(Path(args.first).resolve()),str(Path(args.third).resolve()),
            str(Path(args.fifth).resolve()),args.jobs)
