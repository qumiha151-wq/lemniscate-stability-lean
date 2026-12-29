"""Integer/rational construction and independent residual test for three tail corrections."""
from fractions import Fraction as F
from math import comb
from pathlib import Path

TMAX=30
ZMAX=18
EMAX=12
SCALE=2**42

# Monomials t^i z^j V^k eta^l, where t=1-u, z=zeta.
# U can be factored out of an entire polynomial.
class Poly(dict):
    def __add__(self,b):
        c=Poly(self)
        for m,v in cast(b).items():
            c[m]=c.get(m,0)+v
            if not c[m]: del c[m]
        return c
    __radd__=__add__
    def __neg__(self):
        return Poly({m:-v for m,v in self.items()})
    def __sub__(self,b):
        return self+(-cast(b))
    def __rsub__(self,b):
        return cast(b)+(-self)
    def __mul__(self,b):
        c=Poly()
        b=cast(b)
        for (i,j,k,l),v in self.items():
            for (p,q,r,s),w in b.items():
                m=(i+p,j+q,k+r,l+s)
                if k+r<2:
                    c[m]=c.get(m,0)+v*w
                else:
                    a=(i+p+1,j+q,0,l+s)
                    d=(i+p+2,j+q,0,l+s)
                    c[a]=c.get(a,0)+2*v*w
                    c[d]=c.get(d,0)-v*w
        return Poly({m:v for m,v in c.items() if v})
    __rmul__=__mul__
    def __truediv__(self,b):
        return self*F(1,b)
    def diff(self,n):
        c=Poly()
        for m,v in self.items():
            if m[n]:
                a=list(m); a[n]-=1
                c[tuple(a)]=v*m[n]
        return c
    def dz(self):
        return self.diff(1)
    def dt(self):
        return self.diff(0)
    def trig(self):
        return E*self.dz()-z*self.diff(3)
    def part(self,k):
        return Poly({(i,j,0,l):v for (i,j,b,l),v in self.items() if k==b})
    def trunc(self):
        return Poly({m:v for m,v in self.items() if m[0]<=TMAX and m[1]<=ZMAX})
    def quant(self):
        return Poly({m:F(round(v*SCALE),SCALE) for m,v in self.trunc().items() if round(v*SCALE)})
    def expr(self):
        c=Poly()
        for (i,j,k,l),v in self.items():
            for (_,q,_,_),w in EXP[l].items():
                a=i,j+q,k,0
                c[a]=c.get(a,0)+v*w
        return Poly({m:v for m,v in c.items() if v})
    def size(self):
        return sum(abs(v)*F(1,4**j)*F(21,20)**l for (i,j,k,l),v in self.items())
    def norm(self):
        return self.expr().size()+self.diff(3).size()*F(2,4**(2*EMAX+2))

def cast(x):
    if isinstance(x,Poly):return x
    return Poly({(0,0,0,0):F(x)}) if x else Poly()
t,z,V,E=[Poly({tuple(int(i==j) for j in range(4)):F(1)}) for i in range(4)]
u=1-t
p=V*E+u*z
q=u*E-V*z
EXP=[cast(1)]
eta=-cast(1)+Poly({(0,2*i,0,0):F(comb(2*i,i),(2*i-1)*4**i) for i in range(1,EMAX+1)})
for j in range(6): EXP.append(EXP[-1]*eta)

def der(g,odd):
    b=g.part(0); a=g.part(1)
    if odd:
        return (1-3*u*u)*a - 2*u*(1-u*u)*a.dt() + V*(b-2*u*b.dt())
    return -(1-u*u)*a.dt()-u*a - V*b.dt()

def shift(g,odd,lam):
    return p*(der(g,odd)*(F(1,2) if odd else u) + u*g.trig()+lam*V*g)

# Integrate in oscillator phase. A residual at high t-degree is checked later.
def primitive(h,odd):
    h=h.expr().trunc()
    g=Poly()
    for j in range(1+ZMAX):
        b=F(0);a=F(0);d=F(0)
        for i in range(TMAX+1):
            y=h.get((i,j,0,0),0)
            b,a=a,((6*i*a-(2*i-1)*b-y)/(4*i+2) if odd else (i*a-y)/(2*i+1))
            if a:g[i,j,1,0]=a
        for i in range(TMAX,-1,-1):
            w=h.get((i,j,1,0),F(0))
            if odd:
                d=(w+2*(i+1)*d)/(2*i+1)
                if d:g[i,j,0,0]=d
            elif i<TMAX and w:g[i+1,j,0,0]=-w/(i+1)
    return g.quant()

# M(f) is the polynomial mean in phi, with gamma taken rational for choosing guesses.
c=F(137083974313339,10**14)
y=c/3
umom=[F(1),y]
for i in range(2,TMAX+8):
    umom.append(umom[-2]*F(2*i-3,2*i-1))
tmom=[sum(comb(i,j)*(-1)**j*umom[j] for j in range(i+1)) for i in range(len(umom))]
def mean(h):
    a=Poly()
    for (i,j,k,l),w in h.items():
        if k==0:a[0,j,0,l]=a.get((0,j,0,l),0)+tmom[i]*w
    return a
def make(h,lam,depth=4):
    out=[]
    for i in range(depth):
        odd=(i%2==0)
        g=primitive(h,odd)
        if not odd:
            # solve the mean equation for a phase-independent term
            m=mean(shift(g,False,lam))
            inveta=-Poly({(0,2*j,0,0):F(comb(2*j,j),4**j) for j in range(EMAX+1)})
            H=(-3*m.expr()*inveta).trunc()
            g+=Poly({k:v/(2*lam+k[1]) for k,v in H.items()}).quant()
        out.append(g)
        h=-shift(g,odd,lam);lam+=F(3,2)
    return out

def bern(h):
    coeff=h.expr()
    b=[{} for _ in range(2)]
    for (i,j,l,_),v in coeff.items():
        b[l].setdefault(j,{})[i]=v
    total=0
    for L in b:
        for j,r in L.items():
            n=max(r)
            a=max(abs(sum(r[i]*comb(m,i)/comb(n,i) for i in r if i<=m)) for m in range(n+1))
            total+=a/F(4**j)
    return total+h.diff(3).size()*F(2,4**(2*EMAX+2))

targets = [p*(u*E-V*z/2),q-c*p*V/2,p+c*p*(u*(E*E-z*z)-V*E*z)]

def verify(index,gs):
    lam=F(1) if index==0 else F(1,2)
    h=targets[index]
    assert len(gs)==4
    for j,g in enumerate(gs):
        odd=j%2==0
        assert all(l==0 and i<=TMAX and k<=1 and b<=ZMAX and
                   (v*SCALE).denominator==1 and abs(v)<500
                   for (i,b,k,l),v in g.items())
        r=h-der(g,odd)
        mag=r.norm()*(1 if odd else F(10,7))
        assert mag<F(4,10**8)
        if j==0:
            assert r.trig().norm()<F(4,10**8)
        if index==0:
            assert g.size()<[F(86,100),F(76,100),F(12,10),5][j]
        h=-shift(g,odd,lam)
        lam+=F(3,2)
    assert bern(h)<[9,16,26][index]
    print('checked', ['I','D','S'][index], 'final residual below', [9,16,26][index])

def tailproof():
    r=primitive(u-y,True)
    assert (der(r,True)-u+y).norm()<F(8,10**9)
    assert abs(3*y-c)==0
    # Growth of -H with its first correction, and the impulse bootstrap
    assert F(31,48)-F(166,100)/(12*F(346,100))>F(3,5)
    assert 2*F(472,1000)/F(346,100)<F(3,10)
    assert F(76,100)+F(2,10**5)+F(10,7)*F(86,100)/12+F(76,100)/(144*F(346,100))+F(10,7)*F(12,10)/12**4+F(5,12**5)/F(346,100)<F(346,400)
    # The first residual needs one integration by parts.
    for i in range(3):
        step=F(346,100)*12
        L=F(1,2) if i else F(1)
        W=F(100,346) if i else F(1,12)
        mag=F(2,10**7)
        corr=mag*W*(3+(1+3+3*L)/(F(3,5)*L))
        for j in range(3):
            corr+=mag*W/(F(3,5)*(L+F(3*j,2)))
            W/=step
        corr+=W*[9,16,26][i]/(F(3,5)*(L+F(9,2)))
        assert corr<([F(1,10**5),F(3,10**5),F(5,10**5)][i])
    print('checked the oscillator constant, tail entry and integral bounds')

def header(gs):
    rows=['/* Generated by jets.py. All entries are integers times 2^-42. */',
          'static const double coeff[12][2][19][31] = {']
    for j,g in enumerate(gs):
        rows.append('[%d]={'%j)
        for k in (0,1):
            rows.append('{')
            for b in range(1+ZMAX):
                v=[int(SCALE*g.get((i,b,k,0),0)) for i in range(1+TMAX)]
                while v and v[-1]==0:v.pop()
                if v: rows.append(' [%d]={'%b+','.join(str(i) for i in v)+'},')
            rows.append('},')
        rows.append('},')
    return '\n'.join(rows+['};',''])

if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Use Python without -O")
    tailproof()
    data=[]
    for i,H in enumerate(targets):
        gs=make(H,F(1) if i==0 else F(1,2))
        verify(i,gs)
        data.extend(gs)
    out=Path(sys.argv[1] if len(sys.argv)>1 else 'jets.h')
    out.write_bytes(header(data).encode('ascii'))
