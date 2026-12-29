"""Two cone entry tests. Python 3 with integers only. 
Ball arithmetic and oscillator normalization adapted from this project's 
OpenProblems/SolitonClassification/Research/HighStress/verify_inner_modes.py.
The shorter proof is in README.zh.md.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("assertions must be enabled")

N = 44
Q = 1 << 155
J = list(range(-N,N+1))

def up(n,d):
    return -(-n//d)

def constant(x):
    return [0]*N+[x]+[0]*N

def delta(j):
    a=constant(0)
    a[N+j]=Q
    return a

def wnorm(a):
    # Upper bound on sum |a_j|(3/2)^|j| on a symmetric grid.
    n=len(a)//2
    s=0
    for j in range(n,0,-1):
        s=up(3*(s+abs(a[n+j])+abs(a[n-j])),2)
    return s+abs(a[n])

def convolution(a,b):
    c=[0]*(4*N+1)
    js=[(j,x) for j,x in enumerate(b) if x]
    for i,x in enumerate(a):
        if x:
            for j,y in js:
                c[i+j]+=x*y
    return c

class Ball:
    """Center coefficients and a single weighted l1 error, all divided by Q."""
    def __init__(self,a,r=0):
        self.a=a
        self.r=r
        assert len(a)==2*N+1 and r>=0
    def norm(self):
        return wnorm(self.a)+self.r
    def __add__(self,b):
        return Ball([x+y for x,y in zip(self.a,b.a)],self.r+b.r)
    def __neg__(self):
        return Ball([-x for x in self.a],self.r)
    def __sub__(self,b):
        return self+(-b)
    def __mul__(self,b):
        c=convolution(self.a,b.a)
        a=[x//Q for x in c[N:3*N+1]]
        for i,x in enumerate(a):
            c[N+i]-=x*Q
        r=wnorm(c)+wnorm(self.a)*b.r+self.r*b.norm()
        return Ball(a,up(r,Q))
    def div(self,d):
        assert type(d) is int and d>0
        a=[x//d for x in self.a]
        r=wnorm([x-y*d for x,y in zip(self.a,a)])+self.r
        return Ball(a,up(r,d))
    def inv_index(self):
        # Multiplier 1/j for j nonzero and zero at j=0.
        return Ball([x//j if j else 0 for x,j in zip(self.a,J)],
                    self.r+wnorm([1]*(2*N+1)))
    def high(self):
        # Multiplier 1/j^2 for |j| >= 3, zero otherwise.
        return Ball([x//(j*j) if abs(j)>=3 else 0 for x,j in zip(self.a,J)],
                    up(self.r,9)+wnorm([1]*(2*N+1)))
    def coeff(self,j):
        return Ball(constant(self.a[N+j]),self.r)
    def at_zero(self):
        return Ball(constant(sum(self.a)),self.r)
    def scalar_image(self,func):
        assert self.a==constant(self.a[N])
        x=self.a[N]
        assert x>self.r
        a,b=sorted((func(x-self.r),func(x+self.r)))
        return Ball(constant(a),b-a+1)
    def sqrt(self):
        return self.scalar_image(lambda x:isqrt(Q*x))
    def inv(self):
        return self.scalar_image(lambda x:Q*Q//x)
    def widen(self,r):
        return Ball(self.a,self.r+r)

one=Ball(constant(Q))
two=one+one
three=two+one
first=Ball(delta(1))+Ball(delta(-1))

def oscillator():
    a=first.a
    for _ in range(30):
        aa=convolution(a,a)
        aaa=convolution(a,aa[N:3*N+1])
        b=aaa[2*N+1]
        a=[Q if abs(j)==1 else Q*aaa[2*N+j]//(j*j*b) if abs(j)>=3 else 0 for j in J]
    assert a==a[::-1] and a[N+1]==Q
    assert all(not x for j,x in zip(J,a) if j%2==0)
    base=Ball(a)
    assert 100*(base-first).norm()<=339*Q//10
    cube=base*base*base
    B=cube.coeff(1)
    numerator=cube.high()
    assert 100*(B.a[N]-B.r)>=314*Q
    assert 100*numerator.norm()<=107*Q
    residual=(numerator*B.inv()-(base-first)).norm()
    assert residual*10**17<Q
    a=base.widen(10*residual)
    B=(a*a*a).coeff(1)
    k=B.sqrt()*a.at_zero().inv()
    assert 0<k.a[N]-k.r and k.a[N]+k.r<Q
    U=a*two.sqrt()*a.at_zero().inv()
    g=(U*U).div(2)-(U*U*U).inv_index()*k.inv().div(2)
    return k,g,(U*g).div(2)

def exp_ball(x):
    assert x.norm()<=Q
    t=one
    out=one
    fac=1
    for j in range(1,21):
        t=(t*x).div(j)
        out=out+t
        fac*=j
    return out.widen(up(3*Q,21*fac))

def tight(f):
    a=f.a
    s=0
    for j in range(N,0,-1):
        s=up(13*(s+abs(a[N+j])+abs(a[N-j])),10)
    return s+abs(a[N])+f.r
def verify():
    k,g,G=oscillator()
    assert k.norm()*20<17*Q
    assert (k.a[N]-k.r)*1000>847*Q
    C=three*g.coeff(0)
    assert (C.a[N]-C.r)*100000>137083*Q
    assert (C.a[N]+C.r)*100000<137085*Q
    print("Unit oscillator 0.847 < frequency < 0.85, 1.37083 < 3 gamma < 1.37085.")
    H=(three*G).div(4)
    P=one-(one+three*g*g).div(16)
    U=three*(P-one)
    X=(k*G).div(4)
    Ep=Ball(delta(1))*exp_ball(X)
    Em=Ball(delta(-1))*exp_ball(-X)
    W=H
    for n in range(1,5):
        T=(P*W).inv_index()+(k*H*W).div(n)
        W=T-(P*T).coeff(0)
    ph=tight(W-(Ep+Em)*Ball(constant(31*Q)).div(200))
    assert 10*ph<Q
    inverse_c=(three*g.coeff(0)).inv()
    W=(three*((one-g*g).div(2)-two*g*inverse_c)).div(4)
    for n in range(9):
        T=W.inv_index()
        T=T-(P*T).coeff(0)-(three*k*(H*W).coeff(0)).div(2*n+1)
        W=P*T+(two*k*H*W-U*T).div(2*n+1)
    en=tight(W-P*(Ep+Em)*Ball(constant(4*Q)).div(5))
    assert 10*en<3*Q
    print("Phase entry at n=5. Weighted error at most",up(ph*100000,Q),"/100000.")
    print("Energy entry at n=9. Weighted error at most",up(en*100000,Q),"/100000.")
verify()
