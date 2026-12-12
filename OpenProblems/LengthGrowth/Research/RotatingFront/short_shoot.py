"""Two-column shooting for a rotating elastic front. Python 3, no packages."""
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


def boundary(v):
    k,h,f,g,w = v
    return ((-18162*k + 57913*h + 100000*f),
            (-87855*k - 51701*h + 100000*(g+w)))


def ceil_grid(x):
    return F(-(-x*q//1), q)


def upper_exp(x):
    # d/dx log(((8+x)/(8-x))^4) = 64/(64-x^2) >= 1.
    assert 0 <= x < 2
    return ceil_grid(((8+x)/(8-x))**4)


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
        return sum(map(abs,diff))
    ry=max(test(k,(2*q*q,p)),test(p,(2*q*q,f),(-1,conv(kk,k))),
           test(f,(2*q,conv(k,g)),(2*q*q,[o])),test(g,(q*q*q,[1]),(-2*q,conv(k,f))))
    rw=0
    for a,b,c,d,e in V:
        rw+=max(test(a,(2*q*q,b)),test(b,(2*q*q,c),(-3,conv(kk,a))),
                test(c,(2*q,conv(g,a)),(2*q,conv(k,d)),(2*q*q,e)),
                test(d,(-2*q,conv(f,a)),(-2*q,conv(k,c))))
    return ry,rw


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


def verify():
    assert -237754174*q < 10**8*p < -237754172*q
    assert 11503531*q < 10**8*o < 11503532*q
    assert 10**13*R*max(sum(map(abs,row)) for row in zip(*W)) < q
    mesh=[(4,56,34)]*16+[(2,56,34)]*8+[(1,56,34)]*40
    E=F(0)
    for i,(z,U,Y,V,m) in enumerate(generate(y,W,mesh)):
        k,h,f,g,_=Y
        lo,hi=interval(k)
        Z=max(F(sum(magp(c[r]) for c in V),q) for r in range(5))
        r1,r2=residual(Y,V,m)
        eps=(r1+R*r2)/(2*q**3)
        K=F(magp(k),q)
        assert K<=F(12,5) and Z<=2
        # Signs on the whole interval, except one midpoint evaluation.
        if i==0:
            assert interval(h)[1] < -2*q
        elif i<10:
            assert 10*hi < -q
        elif i==10:
            assert interval(h)[0] > q
            assert 20*sum(t << (56-j) for j,t in enumerate(k)) > q << 56
        else:
            assert 10*lo > q
        # Euclidean comparison until s=14, then the semigroup norm.
        if i<30:
            km=F(max(0,lo,-hi),q)
            d=max(1-F(3,2)*km**2,F(3,2)*K**2-1)
            mu=max(d+F(magp(f)+magp(g),q),1+d,1+F(magp(g),q))/2
            C=2
        else:
            if i==30:
                E*=6
            du=F(magp(k,q),q)
            mu=F(29,100)+6*max(F(3,2)*(K+1)*du,du+F(magp(g,-o),q),du+F(magp(f,q//2),q))
            C=6
        M=upper_exp(mu/m)
        def advance(D):
            return M*(E+C*(eps+8*(Z*R+D)**2)/m)
        D=ceil_grid(advance(0)*F(101,100))
        assert advance(D)<D and D < F(1,10**9)
        E=D
    # Offset from the circle and approximate two-coordinate response.
    x=[z[0]-q,z[1],z[2]-q//2,z[3]+z[4],0]
    assert max(map(abs,x))*10**7<=35*q
    assert max(map(abs,boundary(x)))*10**10<=100000*q
    T=[boundary(col) for col in U]
    assert all(1000*sum(abs(T[j][i]-100000*q*(i==j)) for j in range(2))<=100000*q for i in range(2))
    print("All 64 slabs and both terminal tests passed.")


if __name__=="__main__":
    verify()
