"""Run every initial box. Estimates do not use the scheduling order."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
from sys import argv
from subprocess import check_output
from time import monotonic
import re

def envelope():
    k,v,f,g=[Q(3)],[Q(6)],[Q(13)],[Q(9)]
    def inflate(x):
        return Q(1001,1000)*x+Q(1,10**5)
    for n in range(11):
        t=Q(1,4*(n+1))
        cube=sum(k[i]*k[j]*k[n-i-j] for i in range(n+1) for j in range(n+1-i))
        kg=sum(k[i]*g[n-i] for i in range(n+1))
        kf=sum(k[i]*f[n-i] for i in range(n+1))
        k.append(inflate(t*v[n]))
        v.append(inflate(t*(2*f[n]+cube/2)))
        f.append(inflate(t*(kg+(4 if n==0 else 0))))
        g.append(inflate(t*(kf+(2 if n==0 else 0))))
    norms=list(map(sum,(k,v,f,g)))
    if any(x>=y for x,y in zip(norms,(7,28,35,34))):raise ValueError('envelope')
    print('Envelope',*[round(float(x),6) for x in norms])

def run(i,n):
    s=check_output([exe,str(i),str(n)],text=True).strip()
    m=re.fullmatch(r'(\d+) cells (\d+) nodes (\d+) leaves (\d+) steps (\d+) local (\d+) depth (\d+) failures 0',s)
    if not m or int(m[1])!=i or int(m[2])!=n or 2*int(m[4])!=int(m[3])+n:
        raise ValueError((i,n,s))
    return tuple(map(int,m.groups()))

def blocks():
    # Split long blocks for scheduling. The coverage check below is independent.
    heavy=[14016,13320,14736,13296,14040,6864,6840,21216,20496,13344,
           19776,19824,19800,7560,20472,20520,14760,14064]
    for j in range(24):
        for i in heavy:
            yield i+(j+10)%24,1
    for i in range(0,38880,24):
        if i not in heavy:yield i,24

if __name__=='__main__':
    start=monotonic()
    exe=str(Path(argv[1]).resolve())
    envelope()
    print(check_output([exe],text=True),end='',flush=True)
    rows=[]
    with ThreadPoolExecutor(max_workers=int(argv[2]) if len(argv)>2 else 4) as pool:
        futures=[pool.submit(run,i,n) for i,n in blocks()]
        for f in as_completed(futures):
            rows.append(f.result())
    rows.sort()
    end=0
    with open('cells.txt','w',encoding='ascii',newline='\n') as file:
        for row in rows:
            if row[0]!=end:raise ValueError('overlap or omission')
            end+=row[1]
            print(*row,file=file)
    if end!=38880:raise ValueError('incomplete')
    print('Cells, nodes, leaves, steps, local passes, maximum depth')
    print(*(max(v) if i==6 else sum(v) for i,v in enumerate(zip(*rows)) if i))
    print('Elapsed seconds',round(monotonic()-start,2))
