"""Integer bounds for the second primitives on the two tails."""
from math import isqrt
from fractions import Fraction as F
M=10**12
def cap(a,d):
    return -(-a//d)
class I:
    __slots__=('a','b')
    def __init__(self,a,b=None):
        self.a=a
        self.b=a if b is None else b
    @staticmethod
    def cast(b):
        return b if isinstance(b,I) else I(b*M)
    def mag(self):
        return max(-self.a,self.b)
    def __add__(x,y):
        y=I.cast(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):
        return I(-x.b,-x.a)
    def __sub__(x,y):
        return x+(-y)
    def __rsub__(x,y):
        return y+(-x)
    def __mul__(x,y):
        if isinstance(y,int):
            return I(min(x.a*y,x.b*y),max(x.a*y,x.b*y))
        q=x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b
        return I(min(q)//M,cap(max(q),M))
    __rmul__=__mul__
    def __truediv__(x,d):
        assert isinstance(d,int) and d>0
        return I(x.a//d,cap(x.b,d))
    def root(x):
        return I(isqrt(x.a*M),isqrt(x.b*M)+1)
def rates():
    c=I(137083,137085)*M/100000
    y=c/3
    eta=I(992*M//1000,M)
    pi2=I(M,11*M//7+1)
    a=I(271*M//1000,457*M//1000)
    ans=[0]*4
    n=128
    for i in range(n):
        u=I(i*M,(i+1)*M)/n
        u2=u*u
        u3=u2*u
        v=(1-u2).root()
        v2=1-u2
        v3=v2*v
        S=-a*u
        H=-a*2*u*v2-u2/2+y*u
        C=u2/4+c*u/3-c*u3/18-H/6-S/3-I(9*M//100)
        A=u2/2+c*u3/18-H/3+S/3+I(9*M//100)
        B=v*(-a*u2/3+u/3+y*u2/3-y-2*pi2/3)
        L1=u/2+c/3-c*u2/6+v2*a/2
        L2=v*(1+c*u/6-u*a)
        J0=v3/9
        J1=3*u/4-7*u3/36-I(M//4)
        J2=-v/2-v3/18
        J3=-u3/36
        for j in range(-8,8):
            z=I(j*M,(j+1)*M)/64
            e=eta
            p=v*e+u*z
            G=e*e*C+e*z*B+z*z*A
            T=2*e*z*(A-C)+(e*e-z*z)*B
            R=p*(u*p*(e*L1+z*L2)+u*T+2*v*G)
            W=e*e*e*J0+e*e*z*J1+e*z*z*J2+z*z*z*J3
            Z=-3*e*e*z*J0+e*(e*e-2*z*z)*J1+z*(2*e*e-z*z)*J2+3*e*z*z*J3
            J=-u*v*(e*e/3+z*z/12)+(u2/2+3*v2/4)*e*z
            H0=p*(u*p*J+u*Z+5*v*W/2)
            ans=[max(x,Y.mag()) for x,Y in zip(ans,(G,R,W,H0))]
    for p,m in zip(ans,[74,61,14,34]):
        assert 100*p<m*M
    print(ans,'units of 10^-12')

def check():
    a=[1166198339,450370457,190585046,84191325,38138693,17565403,8185726,3848342,1821604,866968,414467,198880,95733,46207,22355,10837,5264]
    a=[F(x,2**32) for x in a]+[0,0]
    for y in [F(137083,300000),F(137085,300000)]:
        loss=abs(-2*a[0]+1-y)+sum(abs(-(4*j+2)*a[j]+6*j*a[j-1]-(2*j-1)*(a[j-2] if j>=2 else 0)-(j==1)) for j in range(1,19))
        assert loss<F(11,100000)
    t=F(238,10)
    assert F(127,192)-F(166,100)/(24*F(489,100))>F(64,100)
    assert F(48,100)+F(77,64)/t+F(472,1000)/24<F(489,800)
    assert F(74,100)/24**2+F(61,128)/t**2+F(186,100)*F(11,100000)/F(489,100)<F(23,10000)
    assert F(14,100)/(24**2*F(489,100))+F(34,160)/(t**2*F(487,100))<F(16,100000)
    assert F(83350,100000)>2*F(304,1000)*F(137085,100000)
    assert F(75660,100000)<2*F(276,1000)*F(137083,100000)
    k,v,f,g=([F(x)] for x in (10,31,3,3))
    u=[]
    def coef(a,b,n):
        return sum(a[i]*b[n-i] for i in range(n+1))
    for n in range(15):
        u.append(coef(k,k,n)/2)
        for a,b in zip((k,v,f,g),(v[n],f[n]+coef(k,u,n),coef(k,g,n),coef(k,f,n))):
            a.append(F(1001,1000)*b/(16*(n+1))+F(1,10**5))
    for a,m in zip((k,v,f,g),(14,80,7,7)):
        assert sum(a)<m
    gamma=lambda n:F(n,2**53-n)
    assert 6*87*gamma(160)<F(1,10**11)
    assert 512*gamma(3000)<F(1,2**32)
    assert (14**3+7)*gamma(160)<F(1,2**34)
    print('Rational tail, envelope and rounding checks passed.')
if __name__=='__main__':
    rates()
    check()
