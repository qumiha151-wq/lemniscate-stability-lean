"""Univariate Taylor enclosures and conversion to Bernstein form."""
from flux_center import *
from functools import lru_cache
N=29
@lru_cache(None)
def matrices(d):
    # x^m in the Chebyshev basis, on [-1,1].
    C=arb_mat([[A(comb(m,(m-j)//2))*(1 if j==0 else 2)/2**m
             if j<=m and (m-j)%2==0 else 0 for j in range(N+1)] for m in range(N+1)])
    # Chebyshev polynomial of degree j in the Bernstein basis of degree d.
    B=arb_mat([[sum(((-1)**(j-t)*comb(2*j,2*t)*comb(d-j,u-t)
                     for t in range(max(0,u+j-d),min(j,u)+1)),0)/A(comb(d,u))
                if j<=d else A(0) for u in range(d+1)] for j in range(N+1)])
    return C,B
def jac(j,k):
    a,b,c,e,g,f=k
    return [(a,c),(a+c,b),(e+g,f),(e,g)][j]
def tables(P,j,m,d):
    ctx.cap=N+1
    C,B=matrices(d)
    h=A.pi()/([4,2,4,1][j]*(16 if j==0 else m))
    base=A.pi() if j==3 else A(0)
    roots=[S([h*(2*i+1)-base,h]) for i in range(m)]
    if j==0:
        t=(A(1)/2).atan()/10
        roots[16:]=[S([A.pi()/2+t*(2*i+1),t]) for i in range(5)]
        assert t<h
    rad=[A('.3'),A('.64'),A('1.55'),A('1.55')][j]
    sup=[20,20,5000,5000][j]
    r=h/rad
    rest=sup*r**(N+1)/(1-r)
    terms={jac(j,k):k for p in P for k in p.p}
    tab={};err={};bounds={}
    for b,k in sorted(terms.items()):
        R=[expand(j,k,t) for t in roots]
        A0=arb_mat([[x[i] for i in range(N+1)] for x in R])*C
        Z=A0*B
        ee=max(sum(abs(A0[i,h]) for h in range(d+1,N+1)).upper() for i in range(m))+rest
        err[b]=ee
        bounds[b]=max(abs(v).upper() for v in Z.entries())
        tab[b]=Z
    return tab,err,bounds
def all_tables(P,ms=(21,16,4,16),ds=(11,11,11,11),quiet=False):
    T=[]
    for j in range(4):
        t=tables(P,j,ms[j],ds[j])
        assert all(v<2 for v in t[2].values())
        T.append(t)
        if not quiet:print(j,len(t[0]),float(max(t[1].values())),float(max(t[2].values())),flush=True)
    for i,p in enumerate(P):
        assert sum(abs(v)*2**sum(k) for k,v in p.p.items())<A('1e8')
        sums=A(0);errors=A(0)
        for k,v in p.p.items():
            u=[jac(j,k) for j in range(4)]
            E=[T[j][1][u[j]] for j in range(4)]
            B=[T[j][2][u[j]] for j in range(4)]
            top=prod(b+e for b,e in zip(B,E))
            sums+=abs(v)*top
            errors+=abs(v)*(top-prod(B))
        assert sums<700 and errors<A('1.5e-11')
        if not quiet:print('poly',i,float(sums),float(errors),flush=True)
    return T
def binary(f,M):
    # Check each rounded entry against its enclosing Arb interval.
    vals=[]
    eps=A('2e-16')
    tiny=A('1e-30')
    for a in M.entries():
        b=float(a)
        assert abs(A(b)-a)<eps*abs(a)+tiny
        vals.append(b)
    f.write(struct.pack('<%sd'%len(vals),*vals))

def output(f,T,P,edge):
    A0=sorted({k[:3] for p in P for k in p.p})
    B0=sorted({k[3:] for p in P for k in p.p})
    assert (len(A0),len(B0))==((10,16) if edge else (58,36))
    for p in P:
        for k in p.p:
            assert sum(k[:3])<=6 and sum(k[3:])<=8
            assert k[1]<=2
            if edge:assert k[0]==0
    def tensor(j,K,i,h):
        M=[]
        for v in K:
            k=(0,0,0)+v if j else v+(0,0,0)
            a=T[j][0][jac(j,k)]
            b=T[j+1][0][jac(j+1,k)]
            M.append([a[i,m]*b[h,n] for m in ([11] if j==0 and edge else range(12))
                                         for n in range(12)])
        return arb_mat(M)
    C=arb_mat([[p.p.get(u+v,0) for p in P for v in B0] for u in A0])
    for i in ([15] if edge else range(21)):
        for h in range(8 if edge else 16):
            binary(f,tensor(0,A0,i,h).transpose()*C)
    for i in range(4):
        for h in range(16):
            binary(f,tensor(2,B0,i,h))
def data(path):
    P=build(True)
    verify(P)
    T=all_tables(P)
    with open(path,'wb') as f:
        output(f,T,P[:5],False)
        output(f,T,P[5:],True)

from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
from pathlib import Path
def check(exe,file,jobs,reference):
    def run(i):
        result=check_output([exe,file,str(i)],text=True)
        a,b,c,d,e=map(int,result.split())
        if a!=i or b+c!=64+d or min(b,c,d,e)<0 or e>76:raise ValueError(result)
        return a,b,c,d,e
    with ThreadPoolExecutor(jobs) as pool:rows=list(pool.map(run,range(344)))
    for part in (rows[:336],rows[336:]):
        print('boxes, positive, central, splits, depth',len(part)*64,
              *(sum(v[j] for v in part) for j in (1,2,3)),max(v[4] for v in part))
    Path(reference).write_text(''.join('%d %d %d %d %d\n'%v for v in rows),encoding='ascii')

if __name__=='__main__':
    import sys
    from tempfile import TemporaryDirectory
    if sys.byteorder!='little':raise RuntimeError('Use a little endian machine')
    with TemporaryDirectory() as tmp:
        file=str(Path(tmp)/'angles.dat')
        data(file)
        check(str(Path(sys.argv[1]).resolve()),file,int(sys.argv[2]),'flux.txt')
