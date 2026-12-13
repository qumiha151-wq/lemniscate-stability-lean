"""Integer arithmetic for polynomials in y and exp(ix).
Rows are ascending powers of y. Columns run from -N to N.
The pair (a,b) represents a+ib in the caller's fixed-point units.
"""
from fractions import Fraction as F
from itertools import zip_longest
from gmpy2 import pack, unpack


def mirror(q):
    return [[(a,-b) for a,b in row[:0:-1]]+list(map(tuple,row)) for row in q]


def l1(X):
    return sum(abs(a)+abs(b) for row in X for a,b in row)


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def conv(A,B):
    """Exact bivariate convolution by substitution at an integer.

    stride = output bandwidth in columns, so no exponent collision.
    Each output component is bounded by l1(A)*l1(B) < base/2.
    Consequently addition of the half-radix vector puts every digit in
    [0, base). No floating-point operation occurs.
    """
    m,n = len(A[0]),len(B[0])
    stride = m+n-1
    height = len(A)+len(B)-1
    assert all(len(r)==m for r in A) and all(len(r)==n for r in B)
    p = l1(A)
    q = p if A is B else l1(B)
    w = 1 + max(p*q,p,q,1).bit_length()
    half = 1 << (w-1)
    def encode(X,col):
        pad = [half]*(stride-len(X[0]))
        v = []
        for r in X:
            v.extend(c[col]+half for c in r)
            v.extend(pad)
        return pack(v,w)-pack([half]*len(v),w)
    x = encode(A,0)
    y = encode(A,1)
    if A is B:
        a,b = (x-y)*(x+y),2*(x*y)
    else:
        u = encode(B,0)
        v = encode(B,1)
        r,s = x*u,y*v
        a,b = r-s,(x+y)*(u+v)-r-s
    shift = pack([half]*(stride*height),w)
    def decode(t):
        assert t+shift >= 0
        z = unpack(t+shift,w)
        assert len(z) <= stride*height
        z.extend([0]*(stride*height-len(z)))
        return [int(c)-half for c in z]
    r,s = decode(a),decode(b)
    return [list(zip(r[i:i+stride],s[i:i+stride]))
            for i in range(0,stride*height,stride)]


def derivatives(q):
    N = len(q[0])//2
    v = [[(-k*b,k*a) for k,(a,b) in enumerate(row,-N)] for row in q]
    w = [[(-k*b,k*a) for k,(a,b) in enumerate(row,-N)] for row in v]
    return v,w


def nearest(x,den):
    return (2*x+den)//(2*den)


def forces(v,w,h,Q,G):
    """Compute h*mean(H) exactly and approximate h*(D H - v*w).
    H = w^2 - v^4/2. The nonzero Fourier coefficient at k of
    D H - v*w is (H_k+k^2*(v^2)_k/2)/(ik), since (v^2)'=2*v*w.
    Positive modes of the latter are returned in units of 1/G.
    """
    N = len(v[0])//2
    vv = conv(v,v)
    ww = conv(w,w)
    quad = conv(vv,vv)
    L,U = [],[]
    scale = F(h,2*Q**4)
    num = scale.numerator*G
    den = scale.denominator
    for j,row in enumerate(quad):
        small = j < len(vv)
        h0 = (2*Q*Q*ww[j][2*N][0] if small else 0)-row[4*N][0]
        L.append(h0*scale)
        t = [(0,0)]
        for k in range(1,4*N+1):
            a,b = row[4*N+k]
            if small and k<=2*N:
                c,d = ww[j][2*N+k]
                e,f = vv[j][2*N+k]
                a -= Q*Q*(2*c+k*k*e)
                b -= Q*Q*(2*d+k*k*f)
            t.append((nearest(-b*num,k*den),nearest(a*num,k*den)))
        U.append(t)
    # Each of the two real components is rounded within 1/(2G).
    return L,U,F(2*len(U)*4*N,G)


def trace_product(U,W,G,Fw):
    """Imaginary part of the spatial mean of U*W. U is real, zero mean."""
    m = len(W[0])//2
    r = [0]*(len(U)+len(W)-1)
    ws = [[(a+c,b-d) for (d,a),(b,c) in zip(row[m+1:],row[m-1::-1])] for row in W]
    # contribution of k>0 is Re(U_k)*(Im(W_{-k})+Im(W_k))
    #                       + Im(U_k)*(Re(W_{-k})-Re(W_k)).
    for j,row in enumerate(U):
        for l,t in enumerate(ws):
            r[j+l] += sum(x*a+y*b for (x,y),(a,b) in zip(row[1:],t))
    return [F(a,G*Fw) for a in r]


def add(a,b):
    return [x+y for x,y in zip_longest(a,b,fillvalue=0)]


def product(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def cheb_norm(c):
    """Return a uniform absolute bound, then an upper bound on [-1,1]."""
    from math import comb
    t = [0]*len(c)
    for j,x in enumerate(c):
        for k in range(j+1):
            t[abs(j-2*k)] += F(x*comb(j,k),1<<j)
    z = sum(map(abs,t[1:]))
    return abs(t[0])+z,t[0]+z


def cubic(ctrl):
    """Coefficients of B((1+y)/2), followed by its derivative in u."""
    a,b,c,d = (F(x,8*10**12) for x in ctrl)
    p = [a+3*b+3*c+d,-3*a-3*b+3*c+3*d,3*a-3*b-3*c+3*d,-a+3*b-3*c+d]
    return p,[2*p[1],4*p[2],6*p[3]]
