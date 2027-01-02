"""Coefficient reconstruction for the normalized elastic flow inequalities.
Run in a directory containing flux_weights.txt. Requires python-flint 0.9.0.
"""
from flint import arb as A, arb_series as S, ctx
from itertools import product
from pathlib import Path
from math import comb
import struct
if not __debug__:raise RuntimeError('assertions must be enabled')
ctx.prec=192
def deg(n,k):
    return [v for v in product(range(n+1),repeat=3) if sum(v)<=n and v[k]<=1]
class poly:
    def __init__(self,v=0):
        if isinstance(v,dict):self.p=v
        elif isinstance(v,poly):self.p=v.p
        elif v==0:self.p={}
        else:self.p={(0,)*6:v}
    def __add__(self,other):
        p=self.p.copy()
        for k,y in poly(other).p.items():
            x=p.get(k,0)+y
            if x:p[k]=x
            else:p.pop(k,None)
        return poly(p)
    def __neg__(self):return poly({k:-j for k,j in self.p.items()})
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return -self+v
    __radd__=__add__
    def __mul__(self,v):
        p={}
        for k,x in self.p.items():
            for j,y in poly(v).p.items():
                e=tuple(a+b for a,b in zip(k,j))
                p[e]=p.get(e,0)+x*y
        return poly(p)
    __rmul__=__mul__
    def __pow__(self,n):
        a=poly(1)
        for i in range(n):a=a*self
        return a
    def trans(self,sign):
        return poly({k:y*(-1)**sum(k[i] for i in sign) for k,y in self.p.items() if k[0]==0})
    def diff(self,i):
        return poly({k[:i]+(k[i]-1,)+k[i+1:]:k[i]*v for k,v in self.p.items() if k[i]})
Z=[poly({tuple(int(i==j) for j in range(6)):1}) for i in range(6)]
z,w,s,x,y,r=Z
def generate(D,v):
    m,n,o=D
    G=poly({(0,0,0,0,0,j):v[j] for j in range(o+1)})
    H=poly({a+b:t for (a,b),t in zip(product(deg(m,1),deg(n,0)),v[o+1:])})
    W=G+s*H
    B=r*x*(2*G-r*G.diff(5))+2*s*r*x*H
    F=2*w*G+1.5*w*s*H
    for i,d in enumerate((w*(A(1)/2),-z**3,0,z*y+s*r*(1-x*x),-z*x-s*r*x*y,-s*r*r*x)):
        if i!=2:B+=H.diff(i)*d
    for i,d in enumerate((-z*w*(A(1)/2),1-w*w,-s*w*(A(1)/2))):
        F+=H.diff(i)*s*d
    return W,B,F

def at(P,Q):
    return sum((v*mon(Q,k) for k,v in P.p.items()),A(0))
def mon(Q,k):
    P=A(1)
    for a,i in zip(Q,k):
        if i:P*=a**i
    return P
def formula():
    a0,b0,c0,d0=[A(t)/100 for t in (-2,90,-27,2)]
    R=r*r;K=1-2*R
    a=(1+b0)*R+a0*K+3*d0*(1-3*R)**2
    b=(1-a0-2*b0)*R+b0*K+3*c0*(1-3*R)**2
    ap=a0+3*d0*(1-9*R**2)
    aq=54*d0*R**3
    bp=b0+3*c0*(1-9*R**2)
    F=-b*z*s+6*ap*r*z*z*y+2*bp*r*y*s*s+4*ap*R*z*s+8*aq*x*x*z*s+4*ap*r*x*w
    G=(2*K*ap-a)*z*z*s*s+(b+2*K*bp)*s**4
    return a,F,G
def build(quiet=False):
    v=[A(j)/2**44 for j in Path('flux_weights.txt').read_text().split()]
    assert len(v)==806
    a,b,c=formula()
    s0=1/A(2).sqrt().sqrt();r0=1/A(3).sqrt()
    Q=(s0,A(0),s0,A(0),-r0,r0)
    # g derivative of the original integrand at the unit state.
    base=a*(A(1)/2)+b*s0**2+c
    assert at(base,Q).contains(0)
    Lg=2*r0*(2*at(base.diff(4),Q)+at(base.diff(5),Q))
    if not quiet:print('Lg',Lg)
    U=[];L=[a]
    for j in (0,1):
        W,B,F=generate((4,3,2),v[j*403:(j+1)*403])
        q=6*at(W,Q)
        a1,a2,a3,a4,a5,a6=(6*at(W.diff(i),Q) for i in range(6))
        v0=-q
        vu=-2*q-s0*(a1-a3)/2
        vp=-A(94)/25-2*s0**2*a2
        vh=-Lg-r0*a4
        vg=2*q/3-r0*(2*a5+a6)/3
        if not quiet:print('correction',j,*[float(t) for t in (v0,vu,vp,vh,vg)])
        assert max(map(abs,(v0,vu,vp,vh,vg)))<A('1e-7')
        W+=r*r*(s**4*v0+(z-s)*s**3*vu+w*s*s*(vp/2))+r*s**4*(x*vh+(y+r)*vg)
        B+=r*r*(w*s*s*(vu/2)-z**3*s*(vp/2))+r*s**3*((r*s+z*y)*vh-z*x*vg)
        F+=s*s*r*r*(vp/2)
        assert at(W,Q).contains(0)
        U.append(W);L.extend([b+F,c+B])
    # l_0=4003/2500, l_1=-3853/2500.
    W,V=U
    L+= [W.trans([])+W.trans([3,4])-s**4*r*r*(A(4003)/2500),
         V.trans([])+V.trans([3,4])+s**4*r*r*(A(3853)/2500),W.trans([])-V.trans([1,4])]
    if not quiet:print('entries',[len(P.p) for P in L])
    return L
if __name__=='__main__':build()
