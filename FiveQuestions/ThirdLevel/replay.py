"""Replay all preset cells and the local certificate. Python 3 standard library only."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from subprocess import check_output
from sys import argv
from time import monotonic
from hashlib import sha256
import re

def envelope():
    # Universal bounds for the stored Taylor coefficients, including inflation.
    from fractions import Fraction as Q
    k,v,f,g=[Q(6)],[Q(14)],[Q(44)],[Q(44)]
    def inflate(x):
        return Q(1001,1000)*x+Q(1,10**5)
    for n in range(10):
        t=Q(1,8*(n+1))
        cube=sum(k[i]*k[j]*k[n-i-j] for i in range(n+1) for j in range(n+1-i))
        kg=sum(k[i]*g[n-i] for i in range(n+1))
        kf=sum(k[i]*f[n-i] for i in range(n+1))
        k.append(inflate(t*v[n]))
        v.append(inflate(t*(f[n]+cube/2)))
        f.append(inflate(t*(kg+(5 if n==0 else 0))))
        g.append(inflate(t*(kf+(1 if n==0 else 0))))
    norms=list(map(sum,(k,v,f,g)))
    print('Envelope',*[round(float(c),6) for c in norms])
    if any(a>b for a,b in zip(norms,[11,56,128,128])):
        raise ValueError('envelope')

def period():
    # The Bernoulli half-period is 2 R int_0^(pi/2) (1+sin^2 x)^(-1/2) dx.
    # Expand (3/2 - cos(2x)/2)^(-1/2), keeping even terms.
    from math import comb
    from fractions import Fraction as Q
    lo=sum(Q(comb(4*j,2*j)*comb(2*j,j),4**(3*j)*9**j) for j in range(14))
    hi=lo+Q(9,8*9**14)
    gam=Q(15,2)
    R=Q(1735263,2**20)
    K=Q(1900885,2**20)
    eps=Q(1,2**19)
    P=Q(314159265358979,10**14)
    T=Q(34,8)+Q(748085,8*2**20)
    if not ((R-eps)**4<gam<(R+eps)**4
          and (K-eps)**4<81/gam<(K+eps)**4
          and (T-eps)**4<gam*(P*lo)**4*Q(4,9)
          and gam*((P+Q(1,10**14))*hi)**4*Q(4,9)<(T+eps)**4):
        raise ValueError('period')
    print('Bernoulli point belongs to the half-sized local box.')

def run(i):
    s=check_output([exe,str(i)],text=True).strip()
    m=re.fullmatch(r'(\d+) cells 1 nodes (\d+) leaves (\d+) steps (\d+) local (\d+) depth (\d+) failures 0',s)
    if not m or int(m[1])!=i or 2*int(m[3])!=int(m[2])+1:
        raise ValueError((i,s))
    return tuple(map(int,m.groups()[1:])),s

if __name__=='__main__':
    start=monotonic()
    exe=str(Path(argv[1]).resolve())
    for name in ('integrate.h','verify.c','replay.py'):
        data=Path(name).read_bytes().replace(b'\r\n',b'\n')
        print(name,sha256(data).hexdigest())
    envelope()
    period()
    print(check_output([exe],text=True),end='',flush=True)
    results={}
    with ThreadPoolExecutor(max_workers=int(argv[2]) if len(argv)>2 else 4) as pool:
        todo={pool.submit(run,i):i for i in range(1008)}
        for future in as_completed(todo):
            results[todo[future]]=future.result()
    if sorted(results)!=list(range(1008)):
        raise ValueError('incomplete')
    with open('cells.txt','w',encoding='ascii',newline='\n') as f:
        for i in range(1008):
            print(results[i][1],file=f)
    print('1008 / 1008 checked.')
    print('Nodes, leaves, steps, local passes, maximum depth')
    print(*(sum(col) if j<4 else max(col) for j,col in enumerate(zip(*(a for a,s in results.values())))))
    print('Elapsed seconds',round(monotonic()-start,2))
