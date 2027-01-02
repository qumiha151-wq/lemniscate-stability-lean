"""Reconstruct the normalized shooting data and cover every parameter cell."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
from sys import argv
from rays import prepare

def tasks():
    for m in range(48,80):
        yield (1,m,0,51)
    for m in list(range(0,48))+list(range(96,224)):
        yield (2,m,0,51)
    for m in list(range(32))+list(range(84,224)):
        yield (3,m,0,51)
    for m in list(range(44,63))+list(range(65,84)):
        yield (4,m,0,51)
    for m in (63,64):
        yield (5,m,0,27)
        for a in range(27,47):
            yield (5,m,a,a+1)
        yield (5,m,47,51)

def compute(exe,jobs):
    def one(t):
        v=check_output([exe,*map(str,t)],text=True).strip()
        data=list(map(int,v.split()))
        assert len(data)==11 and data[:4]==list(t)
        assert data[4]==2*data[5]-(t[3]-t[2])
        return data
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        values=list(pool.map(one,tasks()))
    with Path('rotation.txt').open('w',encoding='ascii',newline='\n') as f:
        print('test patch from to nodes leaves depth steps last splits height',file=f)
        for t in values: print(*t,file=f)
    print('test blocks leaves ODE_steps extra_splits depth split_depth')
    for i in range(1,6):
        v=[r for r in values if r[0]==i]
        print(i,len(v),*[sum(r[j] for r in v) for j in (5,7,9)],
              *[max(r[j] for r in v) for j in (6,10)],flush=True)

if __name__=='__main__':
    program=str(Path(argv[1]).resolve())
    jobs=int(argv[2])
    prepare('rays.bin',jobs)
    compute(program,jobs)
