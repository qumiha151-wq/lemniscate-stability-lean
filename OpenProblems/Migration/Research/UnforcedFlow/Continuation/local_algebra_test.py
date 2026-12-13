"""Small independent exact checks for local_algebra.py and local_verify.py.

Run with gmpy2 available on PYTHONPATH or pass --deps work/pydeps.
The references below use only Python integer operations and Fraction.
No archive files are needed. These are software tests, not a proof of
the checks on the full archive.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, factorial, ceil
from random import Random
import sys


# Sparse polynomials with keys (time power, signed frequency) and integer
# coefficient pairs. Direct multiplication does not use radix packing.
def sparse(rows):
    n = len(rows[0])//2
    return {(j,k):(a,b) for j,row in enumerate(rows)
            for k,(a,b) in enumerate(row,-n) if a or b}


def plus(*polys):
    out = {}
    for p in polys:
        for key,(a,b) in p.items():
            x,y = out.get(key,(0,0))
            out[key] = (x+a,y+b)
    return {k:v for k,v in out.items() if v != (0,0)}


def times(p,q):
    out = {}
    for (j,k),(a,b) in p.items():
        for (m,n),(c,d) in q.items():
            idx = j+m,k+n
            x,y = out.get(idx,(0,0))
            out[idx] = (x+a*c-b*d, y+a*d+b*c)
    return plus(out)


def coeff(p,r,s=0):
    return plus({k:(r*a-s*b,r*b+s*a) for k,(a,b) in p.items()})


def dx(p):
    return plus({(j,k):(-k*b,k*a) for (j,k),(a,b) in p.items()})


def trace(p):
    return plus(*[{(j,0):z} for (j,_),z in p.items()])


def dy(p):
    return {(j-1,k):(j*a,j*b) for (j,k),(a,b) in p.items() if j}


def size(p):
    return sum(abs(a)+abs(b) for a,b in p.values())


def scalar(c):
    return {(j,0):(x,0) for j,x in enumerate(c) if x}


def dense(p):
    return [p.get((j,0),(0,0))[0] for j in range(1+max([0]+[k[0] for k in p]))]


def cheb(c):
    # Eliminate the highest power using T_(n+1) = 2 y T_n - T_(n-1).
    u = list(map(F,c))
    T = [[1],[0,1]]
    while len(T)<len(c):
        nxt = [0]+[2*x for x in T[-1]]
        for j,t in enumerate(T[-2]):
            nxt[j] -= t
        T.append(nxt)
    total = 0
    for k in range(len(c)-1,0,-1):
        z = u[k]/T[k][k]
        total += abs(z)
        for j,t in enumerate(T[k]):
            u[j] -= z*t
    assert all(x == 0 for x in u[1:])
    return total+abs(u[0]), total+u[0]


def cubic(ctrl):
    # Direct binomial expansion in 1+y and 1-y.
    poly = [F(0)]*4
    for k,a in enumerate(ctrl):
        for i in range(k+1):
            for j in range(4-k):
                poly[i+j] += F(a*comb(3,k)*comb(k,i)*comb(3-k,j)*(-1)**j,
                               8*10**12)
    return poly,[2*j*poly[j] for j in range(1,4)]


def check_conv(A,rng):
    for n in [0,1,6,31,64,127,320]:
        b = (1<<n)-1
        def matrix(h,w):
            return [[(rng.randint(-b,b),rng.randint(-b,b))
                     for _ in range(w)] for _ in range(h)]
        a = matrix(3,5)
        for c in [a,list(a),matrix(4,7),matrix(1,1),[[(0,0)]],
                  [[(-b,b),(b,b),(b,-b)]]]:
            z = A.conv(a,c)
            assert len(z)==len(a)+len(c)-1
            assert all(len(row)==len(a[0])+len(c[0])-1 for row in z)
            assert sparse(z)==times(sparse(a),sparse(c))


def check_force(A,v,w,h,Q,G):
    # Compute U from the unmodified formula primitive(H) - v*w.
    L,U,rounding = A.forces(v,w,h,Q,G)
    V,X = sparse(v),sparse(w)
    VV,P = times(V,V),times(V,X)
    H = plus(coeff(times(X,X),2*Q*Q),coeff(times(VV,VV),-1))
    n = len(v[0])//2
    assert len(L)==len(U)==4*len(v)-3
    assert all(len(row)==4*n+1 and row[0]==(0,0) for row in U)
    error = 0
    for j,row in enumerate(U):
        a,b = H.get((j,0),(0,0))
        assert b == 0 and L[j] == h*a/(2*Q**4)
        assert P.get((j,0),(0,0)) == (0,0)
        for k,(x,y) in enumerate(row[1:],1):
            a,b = H.get((j,k),(0,0))
            c,d = P.get((j,k),(0,0))
            real = h*(F(b,2*k*Q**4)-F(c,Q**2))
            imag = h*(-F(a,2*k*Q**4)-F(d,Q**2))
            for val,t in [(real,x),(imag,y)]:
                delta = G*val-t
                assert -1 <= 2*delta < 1
                error += 2*abs(delta)/G
    assert error<=rounding==F(2*len(U)*4*n,G)
    return L,U,rounding


def check_tangent(V,q,v,W):
    Q,Fw = V.Q,V.Fw
    w = sparse(W)
    z = trace(sparse(q))
    t = trace(w)
    assert all(im == 0 for _,im in z.values())
    # Direct residuals dW - i W dq in the two coordinates.
    ex = plus(coeff(dx(w),Q),coeff(times(w,sparse(v)),0,-1))
    ey = plus(coeff(dy(t),Q),coeff(times(t,dy(z)),0,-1))
    a = F(z.get((0,0),(0,0))[0],Q)
    x,y = t.get((0,0),(0,0))
    assert abs(a)<=4 and F(4**32,factorial(32))<=F(1,10**15)
    e = F(1,10**15)
    for par,c in enumerate([x,y]):
        part = sum((-1)**(j//2)*a**j/factorial(j) for j in range(par,32,2))
        e += abs(part-F(c,Fw))
    vals = e,F(size(ey),Q*Fw),F(size(ex),Q*Fw)
    assert vals == V.tangent(q,v,W)
    return vals


def check_verify(A,V,q,W,curves,h):
    Q,G,Fw = V.Q,V.G,V.Fw
    v,w = A.derivatives(q)
    assert sparse(v)==dx(sparse(q)) and sparse(w)==dx(sparse(v))
    L,U,roundU = check_force(A,v,w,h,Q,G)
    # Full two-sided multiplication, retaining just the mean at k=0.
    both = {(j,k):(a,b) for j,row in enumerate(U) for k,(a,b) in enumerate(row)}
    both.update({(j,-k):(a,-b) for (j,k),(a,b) in list(both.items())})
    avg = times(both,sparse(W))
    C = [F(avg.get((j,0),(0,0))[1],G*Fw) for j in range(len(U)+len(W)-1)]
    assert C == A.trace_product(U,W,G,Fw)
    e0,ey,ex = check_tangent(V,q,v,W)
    for c in curves:
        assert A.cubic(c)==cubic(c)
    _,de = cubic(curves[0])
    b,db = cubic(curves[1])
    ef = cheb(dense(plus(scalar(L),scalar(de))))[0]
    df = cheb(dense(plus(times(scalar(L),scalar(b)),coeff(scalar(C),-1),
                          coeff(scalar(db),-1))))[1]
    Bsize = cheb(b)[0]
    M = F(size(both),G)
    e = F(1,2**71),F(3,2**65),F(9,2**62)
    d0,d1,d2 = e
    a,r = F(size(sparse(v)),Q),F(size(sparse(w)),Q)
    eH = h*(2*r*d2+d2**2+2*d1*(a+d1)**3)
    eP = h*(r*d1+a*d2+d1*d2)
    eR = 14*eH + eP + roundU + M*(e0+ey+7*ex+d0)
    assert V.verify(q,e,h,W,curves) == [
        ef,eH,df,Bsize,eR,ef+eH,df+Bsize*eH+eR,M,ex,ey,e0,eP,roundU,*e]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deps",help="directory containing gmpy2")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    import numpy  # keep the primary environment's NumPy
    if args.deps:
        sys.path.insert(0,args.deps)
    import gmpy2
    import local_algebra as A
    import local_verify as V
    print("NumPy",numpy.__version__,"gmpy2",gmpy2.version())
    rng = Random(7263)
    check_conv(A,rng)
    for degree in (0,1,2,5,17,33,64,67):
        c = [F(rng.randrange(-100,101),rng.randrange(1,50)) for _ in range(degree+1)]
        assert cheb(c) == A.cheb_norm(c)
    for x in range(-33,34):
        for d in range(1,12):
            assert -d <= 2*(x-d*A.nearest(x,d)) < d
    for n,m,d,r in [(0,0,0,0),(0,3,2,4),(2,1,0,3),(1,7,3,0),
                    (3,4,2,3),(2,8,3,4),(1,5,4,2)]:
        def z():
            return rng.randrange(-V.Q//64,V.Q//64)
        q = [[(z(),0)]+[(z(),z()) for _ in range(n)] for _ in range(d+1)]
        full = A.mirror(q)
        for pos,all_modes in zip(q,full):
            assert all_modes[n:]==pos and all_modes[:n]==[(a,-b) for a,b in pos[:0:-1]]
        W = [[(z(),z()) for _ in range(2*m+1)] for _ in range(r+1)]
        curves = [[rng.randrange(-10**12,10**12) for _ in range(4)] for _ in range(2)]
        check_verify(A,V,full,W,curves,F(123,4567))
        if n and d:
            check_verify(A,V,full,V.direction(full,0),curves,F(3,1<<42))
    c = V.LIMITS
    upper = 14*c[1]+c[11]+c[12]+c[7]*(c[10]+c[9]+7*c[8]+c[13])
    assert c[0]+c[1] <= F(1,50000) and c[2]+c[3]*c[1]+upper <= 0
    for x in [c[2],c[2]-F(1,10**17),c[2]+F(1,10**17)]:
        assert 0 <= ceil(V.UNIT*x)-V.UNIT*x < 1
    print("Passed signed convolution, all force and trace coefficients, both tangent")
    print("residuals, Taylor start, Chebyshev and Bernstein bounds, all 16 columns.")
    print("Implied upper bounds (log, drift):",c[0]+c[1],c[2]+c[3]*c[1]+upper)


if __name__ == "__main__":
    main()
