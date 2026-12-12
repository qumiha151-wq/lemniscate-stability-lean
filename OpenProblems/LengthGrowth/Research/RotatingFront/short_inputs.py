"""Two-column shooting for a rotating elastic front. Python 3, no packages."""
from pathlib import Path
import re
from fractions import Fraction as F
from operator import mul

if not __debug__:
    raise RuntimeError("assertions must be enabled")

q = 2**128
p = -809035527403023281106366189113116557190
o = 39144488583636033607224698318675318085
y = [0, p, 0, 0, o]
W = [[0, a << 88, 0, 0, b << 88] for a,b in
     ((-33079, -1473659), (-1691909, -181365))]
R = F(3,10**8)


def conv(a,b):
    return [sum(a[k]*b[i-k] for k in range(max(0,i+1-len(b)), min(len(a),i+1)))
            for i in range(len(a)+len(b)-1)]


def poly2(y, W, step, order, var):
    """Local variable in [0,1], physical length 1/step, grid denominator q."""
    k,p,f,t=[[v] for v in y[:4]]
    kk=[]
    for n in range(order):
        den=step*(n+1)
        kn=k[::-1]
        kk.append(sum(map(mul,k,kn))//q)
        k.append(p[n]//den)
        p.append((2*q*f[n]-sum(map(mul,kk,kn)))//(2*q*den))
        f.append((sum(map(mul,t,kn))+(o*q if n==0 else 0))//(q*den))
        t.append(((q*q//2 if n==0 else 0)-sum(map(mul,f,kn)))//(q*den))
    rows = [k,p,f,t,[o]]
    cols = []
    for col in W:
        a,b,c,d,e=[[v] for v in col]
        for n in range(var):
            den=step*(n+1)
            ar=a[::-1]
            a.append(b[n]//den)
            b.append((2*q*c[n]-3*sum(map(mul,kk,ar)))//(2*q*den))
            c.append((sum(map(mul,t,ar))+sum(map(mul,k,d[::-1]))+(e[0]*q if n==0 else 0))//(q*den))
            d.append(-(sum(map(mul,f,ar))+sum(map(mul,k,c[n::-1])))//(q*den))
        cols.append([a,b,c,d,e])
    return rows,cols


def residual(Y,V,step):
    """Physical-time defects at scale 2*q^3, with all convolutions exact."""
    k,p,f,g,_=Y
    kk=conv(k,k)
    def test(a,*terms):
        diff=[-(i+1)*2*q*q*step*c for i,c in enumerate(a[1:])]
        diff.extend([0]*(max(len(w) for _,w in terms)-len(diff)))
        for s,w in terms:
            for i,x in enumerate(w):
                diff[i]+=s*x
        return sum(t*t for t in diff)
    ry=sum([test(k,(2*q*q,p)),test(p,(2*q*q,f),(-1,conv(kk,k))),
           test(f,(2*q,conv(k,g)),(2*q*q,[o])),test(g,(q*q*q,[1]),(-2*q,conv(k,f)))])
    rw=0
    for a,b,c,d,e in V:
        rw+=sum([test(a,(2*q*q,b)),test(b,(2*q*q,c),(-3,conv(kk,a))),
                test(c,(2*q,conv(g,a)),(2*q,conv(k,d)),(2*q*q,e)),
                test(d,(-2*q,conv(f,a)),(-2*q,conv(k,c)))])
    return ry,rw


DEG=56
WIDTH=832
BASE=1<<WIDTH

def packed(y,V,m):
    """Return squared coefficient masses using one middle digit per bundle."""
    # Every input has at most 57 coefficients with absolute value <4q.
    # Each scaled defect has l1 <2^411, using q=2^128, m<=4.
    assert 1<=m<=4
    assert all(len(r)<=57 and all(abs(t)<4*q for t in r) for c in (y,*V) for r in c)
    def evalpack(rev):
        def pack(r):
            t=0
            for a in (r if rev else reversed(r)):
                t=(t<<WIDTH)+a
            return t<<(WIDTH*(DEG+1-len(r))) if rev else t
        def deriv(r):
            return m*pack([i*r[i] for i in range(1,len(r))])
        scale=q*pack([1])
        k,p,f,g,o=map(pack,y)
        Y=[2*scale**2*(p-deriv(y[0])),2*scale**2*(f-deriv(y[1]))-k**3,
           2*scale*(k*g+scale*(o-deriv(y[2]))),
           scale*(scale**2-2*k*f-2*scale*deriv(y[3]))]
        W=[]
        for w in V:
            a,b,c,d,e=map(pack,w)
            W.extend([2*scale**2*(b-deriv(w[0])),2*scale**2*(c-deriv(w[1]))-3*k*k*a,
                      2*scale*(g*a+k*d+scale*(e-deriv(w[2]))),
                      -2*scale*(f*a+k*c+scale*deriv(w[3]))])
        return Y,W
    def norm2(z,zrev):
        n=sum(x*y for x,y in zip(z,zrev))
        return ((n+(1<<(3*DEG*WIDTH-1)))>>(3*DEG*WIDTH))%(1<<WIDTH)
    return tuple(norm2(*item) for item in zip(evalpack(False),evalpack(True)))

def interval(a):
    return (a[0]+sum(min(t,0) for t in a[1:]),a[0]+sum(max(t,0) for t in a[1:]))


def magp(a,b=0):
    return max(abs(i-b) for i in interval(a))


def generate(y,W,L):
    for step,order,var in L:
        Y,V=poly2(y,W,step,order,var)
        y=list(map(sum,Y))
        W=[list(map(sum,c)) for c in V]
        yield y,W,Y,V,step


def up2(n):
    return 1<<(((n-1).bit_length()+1)//2)

def up(x,Q):return (-(-x*Q//1)+1)
def compute():
    rows=[]
    mesh=[(4,56,34)]*16+[(2,56,34)]*8+[(1,56,34)]*40
    D=0
    shot=R
    assert -237754174*q < 10**8*p < -237754172*q
    assert 11503531*q < 10**8*o < 11503532*q
    Q=10**40
    for i,(state,columns,Y,V,step) in enumerate(generate(y,W,mesh)):
        k,h,f,g,_=Y
        lo,hi=interval(k)
        Z=max(F(sum(magp(c[r]) for c in V),q) for r in range(5))
        r1,r2=packed(Y,V,step)
        assert (r1,r2)==residual(Y,V,step)
        assert 5*magp(k)<=12*q
        if i==0:
            assert interval(h)[1] < -2*q
        elif i<10:
            assert 10*hi < -q
        elif i==10:
            assert interval(h)[0] > q
            assert 20*sum(t << (56-j) for j,t in enumerate(k)) > q << 56
        else:
            assert 10*lo > q
        e1,e2=up2(169*r1),up2(338*r2)
        assert e1**2>=169*r1 and e2**2>=338*r2
        eps=(e1+shot*e2)/(2*q**3)
        K=F(magp(k),q)
        if i<30:
            km=F(max(0,lo,-hi),q)
            d=max(1-F(3,2)*km**2,F(3,2)*K**2-1)
            mu=max(d+F(magp(f)+magp(g),q),1+d,1+F(magp(g),q))/2
            C=2
        else:
            if i==30:D*=6
            du=F(magp(k,q),q)
            mu=F(29,100)+6*max(F(3,2)*(K+1)*du,du+F(magp(g,-o),q),du+F(magp(f,q//2),q))
            C=6
        M,Z0,E=up(mu,10**8),up(Z,10**12),up(eps,Q)
        assert mu<F(M,10**8) and Z<F(Z0,10**12)<=2 and eps<F(E,Q)
        n=4//step
        alpha=256*10**8
        b=alpha-M*n
        assert b>0
        F0=F(alpha,b)**64
        def advance(R):
            return F0*(D+F(C*n,4)*(E+8*F((3*10**20*Z0+R)**2,Q)))
        target=up(advance(0)*F(101,100),1)
        assert advance(target)<target<Q//10**9
        assert alpha**64*(4*Q*D+C*n*(E*Q+8*(3*10**20*Z0+target)**2))<b**64*(4*Q*target)
        rows.append((M,Z0,E,target))
        D=target
    src=Path(__file__).resolve().parents[2]/"LengthGrowth"/"ActualFlow"
    budget=(src/"ShortBudget.lean").read_text(encoding="utf8")
    supplied={int(i):tuple(map(int,row.split(", "))) for i,row in
        re.findall(r"\| (\d+) => ⟨([0-9, ]+)⟩",budget)}
    assert supplied==dict(enumerate(rows))
    end=(src/"ShortLast.lean").read_text(encoding="utf8").split("def W48 :")[0]
    assert list(map(int,re.findall(r"(-?\d+) / 2\^128",end)))==state+columns[0]+columns[1]
    print("All 64 rows and 15 endpoint coordinates agree. Final D =",F(D,Q))

if __name__=="__main__":
    compute()
