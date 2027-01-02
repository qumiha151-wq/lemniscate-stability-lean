"""Certificate for the cubic term at a reflection of the frozen problem.

Run with Python 3 and python-flint 0.9.0, with assertions enabled.
The companion proof explains the truncation and infinite-interval error.
"""
from flint import arb,arb_series as series,ctx
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Cyclic'))
import jets
if not __debug__: raise RuntimeError("Use Python with assertions enabled")
ctx.cap=16
ctx.prec=420
TICKS=640
M=114
indices=[0,4,5,8,9,10,12,13,14,15]
def coeff(a,i):
    return a[i] if i<len(a) else arb(0)
def mag(a):
    return sum(abs(coeff(a,i)) for i in indices)
def new(x):
    return series([x])
def root(x):return x.sqrt()
def initial():
    k=series([arb(-168346)/10**6,0,0,0,arb(1)/1024])
    q=series([0]*5+[arb(1)/1024])
    p=root(1-q*q)
    return k,-k*k*q/(2*p),p,q,new(0)
facs=[arb(1)/(32*i+32) for i in range(M)]
def evolve(start,m):
    k,v,p,q,l=([w] for w in start)
    g=[]
    for i in range(m):
        mul=facs[i]
        u=sum(b*c for b,c in zip(k,reversed(k)))/2
        g.append(u)
        v.append((-p[i]-sum(b*c for b,c in zip(k,reversed(g))))*mul)
        l.append(q[i]*mul)
        q.append(sum(b*c for b,c in zip(k,reversed(p)))*mul)
        p.append(-sum(b*c for b,c in zip(k,reversed(q[:-1])))*mul)
        k.append(v[i]*mul)
    return [k,v,p,q,l]
def tick(state):
    jets=evolve(state,M)
    assert all(a.prec>=16 for co in jets for a in co)
    assert all(sum(mag(a)*7**i for i,a in enumerate(co)) < 256 for co in jets)
    assert all(sum(mag(a) for a in co) < b for co,b in zip(jets,[8,22,3,3,25]))
    eps=arb(0,arb(2)**(-290))
    return [series([coeff(total,i)+eps if i in indices else arb(0) for i in range(16)]) for total in map(sum,jets)]
def run(n=TICKS):
    state=initial()
    for j in range(n):
        state=tick(state)
    return state
def snorm(x,r=1):
    return sum(abs(coeff(x,i))*r**(i//4) for i in indices)
def align(s0):
    js=evolve(s0,3)
    def put(t):
        return [(a[0]+t*(a[1]+t*(a[2]+t*a[3]))) for a in js]
    def U(stuff):
        k,v=stuff[:2]
        return k/root(root(k*k*k*k/4+v*v))
    def strip(a):
        return series([coeff(a,i) if i in indices and i else arb(0) for i in range(16)])
    slope=coeff(U(put(series([0,1]))),1)
    assert slope>0
    t=new(0)
    for _ in range(3):
        t=strip(t-U(put(t))/slope)
    return put(t)
def check(state):
    k,v,p,q,l=align(state)
    a=root(k*k*k*k/4+v*v)
    z=(k*k*p/2-v*q)/a
    H=k*k*q/2+v*p
    assert H[0]<-12 and v[0]>0
    assert all(s.prec>=16 for s in (k,v,p,q,l,a,z))
    U=k/root(a); V=v/a
    radius=96
    assert snorm(a-13.5,radius)<arb(1)/10 and snorm(z,radius)<arb(5)/100
    t=1-U*U/2
    zpow=[new(1)];tpow=[new(1)]
    for _ in range(30):
        zpow.append(zpow[-1]*z)
        tpow.append(tpow[-1]*t)
    outputs=[]
    for m in range(2):
        gs=jets.make(jets.targets[m],jets.F(1) if not m else jets.F(1,2))
        jets.verify(m,gs)
        if m==0:
            y=root(a)*z
            f=1/a
        else:
            y=l+a*arb('1.37083974313339','2.6e-8')/2
            f=1/root(a)
        for n,g in enumerate(gs):
            pol=new(0)
            for (i,j,k,l0),c in g.items():
                assert l0==0
                term=tpow[i]*zpow[j]*(arb(int(c*jets.SCALE))/jets.SCALE)
                pol+=term*V if k else term
            if n%2==0: pol*=U
            y=y-f*pol
            f=f/(a*root(a))
        assert y.prec >=16
        def get(i,j):
            return (coeff(y,4*i+5*j)*1024**(i+j)
                +arb(0,arb([6,35][m])/10**6*(arb(1024)/radius)**(i+j)))
        outputs.append([get(i,j) for i,j in [(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(0,3)]])
    (x,b,g,t,u,e,f),(x0,d,g0,p,u0,w,y)=outputs
    R=d/b
    S=(p-R*t)/b
    W=(w-R*e-S*t)/b
    obs=(y-R*f)*x**3-S*b*u*x**2-(W*x-g*S)*b**3/3
    assert b>0 and d>0 and g>0 and obs<-arb(206)/1000 and obs>-arb(214)/1000
    print('Fixed phase and complex tail checks passed')
    print('-214/1000 < obstruction < -206/1000')


if __name__ == '__main__':
    assert (256**3+256)*2**292 < (32*115)*7**114
    jets.tailproof()
    check(run())
