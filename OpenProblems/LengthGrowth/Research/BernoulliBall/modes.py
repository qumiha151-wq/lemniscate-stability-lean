"""Exact arithmetic for the Bernoulli curvature ball. Python 3, standard library."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

def weight(n):
    n = abs(n)
    return (0,45,15,23,87,266,660,1300)[n] if n < 8 else F(13,20)*n**4

def mul(a,b):
    out = {}
    for i,x in a.items():
        for j,y in b.items():
            out[i+j] = out.get(i+j,0)+x*y
    return out

a = {1:F('1.19561045'), 3:F('-.05389540'), 5:F('.00232922'), 7:F('-.00010065')}
a.update({-j:-x for j,x in list(a.items())})
a2 = mul(a,a)
a3 = mul(a2,a)
a4 = mul(a3,a)
def d(j,m):
    return F(j,j+m) if j+m else F(0)

def angles():
    b = {i:t/i for i,t in a.items()}
    # Real Laurent coefficients of the Taylor polynomials, constant omitted below
    c, s, term = {}, {}, {0:F(1)}
    for j in range(21):
        dic = s if j%2 else c
        for i,x in term.items():
            dic[i] = dic.get(i,0)+(-1)**(j//2)*x/factorial(j)
        term = mul(term,b)
    assert sum(abs(x) for x in b.values()) < F('2.44')
    assert F('2.44')**21/factorial(21) < F(1,10**9)
    for dic in c,s:
        assert sum(abs(x) for i,x in dic.items() if abs(i)>10) < F(1,20000)
        for i in range(1,11):
            dic[i] = F(round(dic.get(i,0)*10**7),10**7)
    assert 2*s[1]**2 > F('.74')**2
    assert sum(2*s[i]**2/i**2 for i in range(2,11)) < F('.096')**2
    assert sum((i*x)**2 for i,x in a.items() if abs(i)>1) < F('.231')**2
    return s,c

def quad():
    s,c = angles()
    def mat(i,j):
        m = -i-j
        return (i*i*(F(3,2)*a2.get(m,0)+sum(x*a.get(m-l,0)*d(j,l) for l,x in a.items()))
            +F(16,9)*sum(x*a3.get(m-l,0)*d(j,l) for l,x in a.items())
            +F(5,36)*(a4.get(m,0)-int(m==0)*a4[0]))
    def sym(i,j):
        return (mat(i,j)+mat(j,i))/2
    def entry(i,j,sign):
        val = sym(i,-j)+sign*sym(i,j)
        if sign==1:
            val += 200*i*j*a.get(i,0)*a.get(j,0)
        elif max(i,j)<=10:
            val += (320*s[i]*s[j]+900*c[i]*c[j])/(i*j)
        if i==j:
            val += i**4-F(4,i*i)-F(1,100)-F(103,100)*weight(i)
        return val
    for sign in [-1,1]:
        for start in [1,2]:
            ix = range(start,41,2)
            M = [[entry(i,j,sign) for j in ix] for i in ix]
            for k in range(len(M)):
                assert M[k][k]>0, (sign,start,k)
                for i in range(k+1,len(M)):
                    factor = M[i][k]/M[k][k]
                    for j in range(k+1,len(M)):
                        M[i][j] -= factor*M[k][j]
    print("Four 20-dimensional quadratic forms are positive definite.")

N = 64
shifts = range(-21,22,2)
def tail():
    tot = 0
    for m in shifts:
        u = abs(a.get(m,0))*(F(2,3)+F(1+abs(m),3)+F(1,6))
        v = F(16,9)*abs(a3.get(m,0))+3*sum(abs(x*a2.get(m-l,0))*(1+abs(l)) for l,x in a.items())
        tot += (u+v/N**2)*(2+F(4*N**2,(N-abs(m))**2))
    print("Tail constant less than", (100*tot.numerator//tot.denominator+1)/100)
    assert tot<27

@lru_cache(None)
def pieces(j,m):
    u = a.get(m,F(0))
    v = a3.get(m,F(0))
    p = -u*d(j,m)/6
    q = -p*j*j + (u*j*j/6+8*v/27)*(j==-m)
    q -= sum(x*a2.get(m-l,0)*d(j,l) for l,x in a.items())
    return p-2*u/9, q-8*v/27

def gram():
    prec = 10**7
    h = 2*N+21
    w = {i:int(20*weight(i)) for i in range(-h,h+1)}
    rows = range(-h,h+1)
    G = {i:{} for i in rows}
    for j in range(-N,N+1):
        if not j: continue
        for k in range(-N,N+1):
            if not k: continue
            col = []
            for m in shifts:
                i = -m-j-k
                if not i: continue
                x,y = pieces(i,m)
                p,q = pieces(j,m)
                r,s = pieces(k,m)
                C = (x+p+r)*(i*i+j*j+k*k)+y+q+s
                if not C: continue
                den = w[i]*w[j]+w[j]*w[k]+w[k]*w[i]
                z = isqrt((prec*60*C.numerator)**2*w[i]*w[j]//(C.denominator*den)**2)
                if z: col.append((i,z if C>0 else -z))
            for i,x in col:
                for l,y in col:
                    G[i][l] = G[i].get(l,0)+x*y
    # Schur's test with a positive vector made from powers of |G|.
    r = {i:1 for i in rows}
    for _ in range(16):
        t = {i:sum(abs(x)*r[j] for j,x in G[i].items()) for i in rows}
        if all(t[i]*10000 <= 205**2*prec**2*r[i] for i in rows):
            print("Rounded cubic matrix has operator norm at most 2.05.")
            return
        r = {i:max(1,t[i]) for i in rows}
    raise ArithmeticError('Schur test failed')

if __name__ == '__main__':
    quad()
    tail()
    gram()
