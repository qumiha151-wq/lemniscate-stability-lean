"""Interval jets of the two circular excursions, in the section v=0."""
from excursions import A,C,ctx,r,v,S,CENTERS,chart,cross,step
from flint import arb_poly as P
from itertools import product
import time
assert __debug__ and S==50
D=3
unit=10**10
def names(n,d):
    return sorted((a for a in product(range(d+1),repeat=n) if sum(a)<=d),key=sum)
I=names(3,D)
zero=I[0]
byorder={i:[(a,tuple(x-y for x,y in zip(i,a))) for a in I
          if a!=zero and a!=i and all(x>=y for x,y in zip(i,a))] for i in I}
def subproduct(left,right,k,n):
    return sum((left[a]*right[b] for a,b in byorder[k]),P([])).truncate(n)
def solve_linear(base,h,v0,forcing,m):
    # Binary subdivision in time degree. Each convolution input is applied once.
    F=[[p[j] for j in range(m)] for p in forcing]
    a,b,c,d=[[x] for x in v0]
    inv=[-1/(A(h)*(i+1)) for i in range(m)]
    def run(lo,hi):
        if lo and hi==lo+1:
            j=lo-1
            a.append(inv[j]*b[j])
            b.append(inv[j]*(c[j]+F[0][j]))
            c.append(inv[j]*F[1][j])
            d.append(inv[j]*F[2][j])
        if hi==lo+1:return
        mid=(lo+hi)//2
        run(lo,mid)
        for dest,p,q in ((0,0,a),(1,1,a),(1,2,d),(2,3,a),(2,4,c)):
            z=base[p].truncate(hi-1-lo)*P(q[lo:mid])
            for t in range(mid-1,hi-1):
                F[dest][t]+=z[t-lo]
        run(mid,hi)
    run(0,m+1)
    return tuple(map(P,[a,b,c,d]))
def advance(Y,h,m,bound):
    k={};u={};f={};g={};sq={}
    raw=step([Y[zero]],-h,m)[0]
    k[zero],u[zero],f[zero],g[zero]=map(P,raw)
    x=k[zero]; xx=(x*x).truncate(m+1)
    sq[zero]=xx
    base=(-3*xx*A(.5),g[zero],x,-f[zero],-x)
    for i in I[1:]:
        l=subproduct(k,k,i,m+1)
        forcing=[-(x*l+subproduct(k,sq,i,m))*A(.5),
                 subproduct(k,g,i,m),-subproduct(k,f,i,m)]
        k[i],u[i],f[i],g[i]=solve_linear(base,h,Y[i],forcing,m)
        sq[i]=(2*x*k[i]+l).truncate(m+1)
    for vec in (k,u,f,g):
        s0=A(0);s1=A(0)
        for i in I:
            coeff=list(map(abs,vec[i].coeffs()))
            s0+=sum(coeff)
            s1+=sum(x*y for x,y in zip(coeff,bound))
        assert s0<4 and s1<160,(s0,s1,h)
    err=A(0,A(10**16)/5**m)
    return {i:[sum(vec[i].coeffs())+err for vec in (k,u,f,g)] for i in I}

def initial(center,ch):
    z=list(map(A,center))
    row=cross(ch,z,True,with_normal=True)
    k,u,f,g=cross(ch,z,False)
    # The exact zero is in the box of radius 10^(-77), each derivative < 1000.
    e=A(0,A('1e-72'))
    out={i:[A(0)]*4 for i in I}
    out[zero]=[k+e,A(0),f+e,A(0)]
    for j,p in enumerate([0,2,3]):
        out[tuple(int(j==l) for l in range(3))][p]=A(1)/unit
    return out,row
def go(Y,m=180,verbose=False):
    bound=[5**j for j in range(m+1)]
    t0=time.time()
    for count,h in [(3,12),(5,6),(8,4),(34,2)]:
        for i in range(count*h):
            Y=advance(Y,h,m,bound)
            if verbose and i%10==0:
                print('step',h,i,'sec',round(time.time()-t0,2),
                   [float(max(a.rad() for t in I if sum(t)==k for a in Y[t])) for k in range(4)],flush=True)
    return {i:[a*unit**sum(i) for a in col] for i,col in Y.items()}

from flint import acb_mat as CM,arb_mat as AM
from math import comb
def normal(m=26):
    # Diagonal order: unstable, conjugate, stable, conjugate.
    assert m==26 and A(0)<r.real
    B=CM([[a,a.conjugate(),(-1)**i*a,(-1)**i*a.conjugate()]
        for i,a in enumerate(v)])
    inv=B.inv()
    assert max(sum(abs(B[i,j]) for j in range(4)) for i in range(4))<5
    assert max(sum(abs(inv[i,j]) for j in range(4)) for i in range(4))<A('1.3')
    assert r.real>A('.28') and r.imag>1
    def times(M,t):return [sum(M[i,j]*t[j] for j in range(4)) for i in range(4)]
    basis=names(4,1)[1:]
    U={i:times(B,i) for i in basis}
    H={i:list(map(C,i)) for i in basis}
    sq={i:C(0) for i in basis}
    lam=[r,r.conjugate(),-r,-r.conjugate()]
    omega=[{},{}]
    for n in range(2,m+1):
        for c in range(4):
            for d in range(min(4-c,n+1-c)):
                for a in range(n+1-c-d):
                    b=n-c-d-a
                    t=(a,b,c,d)
                    p=a-c;q=b-d
                    u=v0=w=y=C(0)
                    for i in product(*(range(j+1) for j in t)):
                        if not any(i) or i==t:continue
                        j=tuple(x-z for x,z in zip(t,i))
                        h=U[i][0]
                        u+=h*U[j][0]
                        v0+=h*U[j][2]
                        w+=h*U[j][3]
                        y+=h*sq[j]
                    sq[t]=u
                    f=times(inv,[0,-(3*u+y)/2,w,-v0])
                    res=[]
                    for index,(l,o) in enumerate(((1,0),(0,1),(-1,0),(0,-1))):
                        if (l,o)==(p,q):
                            if index<2:omega[index][c,d]=f[index]
                            else:
                                g=omega[index-2].get((a,b))
                                if g is not None:assert (g+f[index]).contains(0)
                            res.append(C(0))
                            continue
                        h=f[index]
                        for j in range(min(a,c)+1):
                            for k in range(min(b,d)+1):
                                if j+k==0:continue
                                v1=H.get((a-j,b-k,c-j,d-k))
                                if v1 is not None and v1[index]!=0:
                                    h-=(p*omega[0][j,k]+q*omega[1][j,k])*v1[index]
                        res.append(h/(p*r+q*r.conjugate()-lam[index]))
                    H[t]=res
                    U[t]=times(B,res)
    return U
E4=names(4,3)
def chart3(U,x):
    # Taylor coefficients in four independent variables at (z,bar z,0,0).
    z=C(*x)*(-S*r).exp()
    assert abs(z)<A('0.00000065')
    pw=[z**j for j in range(27)]
    rem=A(0,A('1e-49'))
    out={}
    for i,j,k,l in E4:
        v0=[C(rem,rem) for h in range(4)]
        for a in range(i,27-k-l):
            for b in range(j,27-k-l-a):
                if not a+b+k+l:continue
                c=pw[a-i]*pw[b-j].conjugate()*comb(a,i)*comb(b,j)
                v0=[x+c*y for x,y in zip(v0,U[a,b,k,l])]
        out[i,j,k,l]=v0
    return out

def mul(a,b):
    return {i:a[i]*b[zero]+b[i]*a[zero]+sum(a[j]*b[k] for j,k in byorder[i])
            if i!=zero else a[zero]*b[zero] for i in I}
def times_series(powers,x):
    out={i:int(not any(i)) for i in I}
    for k,p in enumerate(powers):
        for _ in range(p):out=mul(out,x[k])
    return out
def invert(J,target,real=False):
    # Formal inverse with zero constant term, truncated in total degree three.
    n=len(next(iter(J)))
    assert n in (3,4)
    mat=AM if real else CM
    lin=mat([[J[tuple(int(j==k) for j in range(n))][t] for k in range(n)] for t in range(n)])
    inv=lin.inv()
    x=[{i:0 for i in I} for k in range(n)]
    for d in range(1,4):
        y={p:times_series(p,x) for p in J if 2<=sum(p)<=d}
        for i in I:
            if sum(i)!=d:continue
            vals=[target[i][t]-sum(c[i]*J[p][t] for p,c in y.items()) for t in range(n)]
            for t in range(n):
                x[t][i]=sum(inv[t,j]*vals[j] for j in range(n))
    return x

def invariant(U,z0,Y):
    H=chart3(U,z0)
    a,b,c,d=invert(H,Y)
    a[zero]=C(*z0)*(-r*S).exp()
    b[zero]=a[zero].conjugate()
    g=mul(a,c)
    h=mul(b,d)
    assert all((g[i]-C(h[i]).conjugate()).contains(0) for i in I)
    return g

def scattering(g,show=False):
    unitG=g[0,0,1]
    v={i:C(g[i])/unitG for i in I}
    table={i:[v[i].real,(-1)**i[2]*v[i].real,(-1)**i[2]*v[i].imag] for i in I}
    basis={i:[A(i[j]==1 and sum(i)==1) for j in range(3)] for i in I}
    vec=invert(table,basis,real=True)
    terms={j:times_series(j,vec) for j in I[1:]}
    read={i:sum(v[j].imag*terms[j][i] for j in I[1:]) for i in I}
    assert read[0,0,1].contains(1)
    for i in [(1,0,0),(0,1,0),(1,1,0)]:
        assert read[i].contains(0)
    L=read[2,1,0]
    assert (L+read[1,2,0]+read[1,0,1]*read[2,0,0]).contains(0)
    if show:
        print('transverse',unitG.str(22))
        print([(i,read[i].str(17)) for i in I if sum(i)>0 and (i[2]==0 or sum(i)<=2)])
    return L

def prove():
    U=normal()
    ch=chart(44)
    for label,center,lo,hi in zip("AB",CENTERS,
                ('0.66987378','0.17736248'),('0.66987379','0.17736249')):
        z0=[A(t)+A(0,A('1e-77')) for t in center]
        jet,row=initial(center,ch)
        Y=go(jet)
        G=chart3(U,z0)
        assert all((C(y)-x).contains(0) for y,x in
                   zip(Y[zero], [g+e for g,e in zip(G[(0,0,0,0)],[1,0,A('.5'),0])]))
        g=invariant(U,z0,Y)
        assert abs(g[0,0,1])>A('0.2')
        val=scattering(g)
        z,k,f,sig,coarse,defect,angle,W=row
        gamma=g[0,0,1]
        omega=W[0]/sig/(g[1,0,0]/gamma).imag
        c=C(0,-1)*omega*z/(2*gamma)
        assert coarse.contains(c)
        from residues import data
        assert all(err.contains(x) for err,x in zip(data[label],(z,c,gamma,omega,val)))
        assert A(lo)<val<A(hi)
        print(label+': cubic coefficient in ('+lo+', '+hi+')',flush=True)
if __name__=='__main__': prove()
