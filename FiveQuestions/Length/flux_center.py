from flux_polynomials import *
from itertools import product
from flint import arb_mat
from math import prod
# angular variables 0,1,2,3.
def expand(j,k,t):
    a,b,c,d,e,f=k
    si=t.sin();co=t.cos()
    if j==0:
        return co**a*si**c*((1-2*si**2*co**2)**(-A(a+c)/4))
    if j==1:
        return si**(a+c)*co**b*((1+si**2)**(A(b)/2))
    if j==2:
        return si**(d+e)*(co/A(2).sqrt())**f
    return co**d*si**e
def center():
    return (A.pi()/4,A.pi()/2,(1/A(2).sqrt()).atan(),-A.pi()/2)
def taylor(L,N):
    ctx.cap=N+1
    C=center()
    z={}
    for j in range(4):
        for p in L:
            for k in p.p:
                idx=(j,k[:3] if j<2 else k[3:])
                if idx not in z:z[idx]=[expand(j,k,S([C[j],1]))[i] for i in range(N+1)]
    ext=[]
    M=[q for q in product(range(N+1),repeat=4) if sum(q)<=N]
    for p in L:
        T=sorted(set(k[:3] for k in p.p))
        R=sorted(set(k[3:] for k in p.p))
        P=[(i,j) for i in range(N+1) for j in range(N+1-i)]
        A0=arb_mat([[z[0,k][a]*z[1,k][b] for k in T] for a,b in P])
        C0=arb_mat([[z[2,k][a]*z[3,k][b] for a,b in P] for k in R])
        B0=arb_mat([[p.p.get(u+v,0) for v in R] for u in T])
        V=A0*B0*C0
        ext.append({q:V[P.index(q[:2]),P.index(q[2:])] for q in M})
    return ext
def mul(P,Q,N):
    M={}
    for u,a in P.items():
        for v,b in Q.items():
            if sum(u)+sum(v)>N:continue
            k=tuple(s+t for s,t in zip(u,v))
            M[k]=M.get(k,0)+a*b
    return M
def determ(E,j,N):
    a,b,c=E[0],E[1+2*j],E[2+2*j]
    h=mul(a,c,N);k=mul(b,b,N)
    return {q:4*h[q]-k[q] for q in h}
def hmatrix(D):
    # For homogeneous term of degree n, distribute between the n(n-1) ordered pairs.
    F={}
    for k,w in D.items():
        n=sum(k)
        if n<2:
            assert w.contains(0)
            continue
        for i in range(4):
            for j in range(4):
                a=k[i]*(k[j]-int(i==j))
                if a==0:continue
                p=tuple(v-int(g==i)-int(g==j) for g,v in enumerate(k))
                if p not in F:F[p]=arb_mat(4,4)
                F[p][i,j]=w*a/(n*(n-1))
    return F
def prec(F):
    V=F[0,0,0,0]
    L=arb_mat(4,4)
    for i in range(4):
        for j in range(i+1):
            a=V[i,j]-sum(L[i,k]*L[j,k] for k in range(j))
            L[i,j]=a.sqrt() if i==j else a/L[j,j]
    P=L.inv()
    return P,{k:P*B*P.transpose() for k,B in F.items()}
def verify(L):
    # The constant and linear terms vanish algebraically.
    N=12
    for p in L[:5]:assert sum(abs(v)*2**sum(k) for k,v in p.p.items())<A("1e8")
    E=taylor(L[:5],N)
    r=A(9)/5000
    for j in (0,1):
        F=hmatrix(determ(E,j,N))
        P,K=prec(F)
        assert sum(v*v for v in P.entries())<700
        for i in range(4):
            e=sum((sum(abs(B[i,k]-int(i==k and sum(u)==0)) for k in range(4))*r**sum(u)
                   for u,B in K.items()),A(0))
            assert e<A('0.90'),(j,i,e)
        # Cauchy estimate on the one-dimensional radial line.
        q=r*4
        assert 700*A('1e17')*q**(N+1)/(1-q) < A('.02')*r**2
    print('Strict central quadratic bound for both functions')
if __name__=='__main__':verify(build(True))
