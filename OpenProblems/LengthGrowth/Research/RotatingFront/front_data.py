"""Integer polynomial and matrix operations for a rotating elastic front."""
from operator import mul

bits = 128
q = 1 << bits
step = 8
length = 112
count = length * step
order_y = 40
order_v = 20

def eye(n, unit):
    return [[unit * (i == j) for j in range(n)] for i in range(n)]

def add(A, B):
    return [[x + y for x, y in zip(a,b)] for a,b in zip(A,B)]

def sub(A, B):
    return [[x - y for x, y in zip(a,b)] for a,b in zip(A,B)]

def norm(A):
    return max(sum(map(abs, row)) for row in A)

def mag(v):
    return max(map(abs,v))

def mm(A,B,shift):
    bt = list(zip(*B))
    return [[sum(map(mul, a, b)) >> shift for b in bt] for a in A]

def mv(A,v,shift):
    return [sum(map(mul, a, v)) >> shift for a in A]

def inv2(A,shift):
    (a,b),(c,d) = A
    det = a*d-b*c
    return [[(x << (2*shift)) // det for x in row] for row in ((d,-b),(-c,a))]

def lift(A,shift):
    return [[x << shift for x in row] for row in A]

def poly(y, ny=order_y, nv=order_v, verify=False):
    # Unit local interval, physical step 1/step. Coefficients are integers / q.
    k,p,f,t,o = [[v] for v in y]
    o = o[0]
    kk = []
    for n in range(ny+1):
        kn = k[::-1]
        kk.append(sum(map(mul, k, kn)) >> bits)
        if n == ny:
            break
        den = (n+1)*step
        p.append(((f[n] << (bits+1)) - sum(map(mul, kk, kn))) // (den << (bits+1)))
        f.append((sum(map(mul,t,kn))+(o*q if not n else 0)) // (den*q))
        t.append(((q*q//2 if not n else 0)-sum(map(mul,f,kn))) // (den*q))
        k.append(p[n] // den)
    cols = []
    vnorm = [0]*(nv+1)
    for col in range(5):
        a,b,c,d,e = [[q*(col == i)] for i in range(5)]
        for n in range(nv):
            den = (n+1)*step
            ar = a[::-1]
            a.append(b[n]//den)
            b.append(((c[n] << (bits+1))-3*sum(map(mul,kk,ar)))//(den << (bits+1)))
            c.append((sum(map(mul,t,ar))+sum(map(mul,k,d[::-1]))+(e[0]*q if not n else 0))//(den*q))
            d.append(-(sum(map(mul,f,ar))+sum(map(mul,k,c[n::-1])))//(den*q))
        for n in range(nv+1):
            vnorm[n] += max(abs(a[n]),abs(b[n]),abs(c[n]),abs(d[n]),e[0] if not n else 0)
        cols.append([sum(row) for row in (a,b,c,d,e)])
    A = list(map(list,zip(*cols)))
    if verify:
        mass = [sum(map(abs,row)) for row in (k,p,f,t)]
        assert 5*mass[0] <= 12*q and mass[1] <= 3*q and mass[2] <= 2*q and mass[3] <= 2*q
        assert sum(vnorm) <= 20*q
        # Residual after degree ny-1. The cubic is evaluated from scratch.
        k2 = [0]*(2*ny+1)
        for i,ki in enumerate(k):
            for j,kj in enumerate(k):
                k2[i+j] += abs(ki*kj)
        ktail = [0]*(ny+2)
        for i in range(ny,-1,-1):
            ktail[i] = ktail[i+1]+abs(k[i])
        yerr = (abs(p[ny])+abs(f[ny]))*2*q*q
        yerr += sum(k2[i]*ktail[max(0,ny-i)] for i in range(2*ny+1))
        yerr += 2*q*sum((abs(f[i])+abs(t[i]))*ktail[ny-i] for i in range(ny+1))
        verr = 0
        for i in range(2*ny+1):
            m = 3*k2[i]
            if i <= ny:
                m += 2*q*(abs(k[i])+abs(t[i])+abs(f[i]))
            if i == 0:
                m += 4*q*q
            verr += m*sum(vnorm[max(nv-i,0):])
        # Conservative extra 10^5/q for all low degree roundoffs.
        assert (yerr + 2*step*q*q*10**5)*10**28 <= 2*step*q**3, yerr/(2*step*q**3)
        assert (verr + 2*step*q*q*10**5)*10**12 <= 2*step*q**3, verr/(2*step*q**3)
    return [sum(k),sum(p),sum(f),sum(t),o], A

def characteristic(a,o):
    # 16 a^2 ((5/4+2 a^2)^2-2) - o^2 with positive denominator cleared
    return a*a*((5*q*q+8*a*a)**2-32*q**4) - o*o*q**4

def terminal(o):
    x,y = q//4,q//2
    while y>x+1:
        m=(x+y)//2
        if characteristic(m,o)>0:
            y=m
        else:
            x=m
    assert characteristic(x,o)<=0<=characteristic(x+1,o)
    # a^2 + b^2 = 5/4 + 2a^2 - o/(4a).
    v = 5*q//4 + 2*x*x//q - o*q//(4*x)
    h = 3*q//2-v
    return [[-h,2*x,q,0,0],[-o-2*x*v//q,-h-4*x*x//q,0,q,q]]
    
def offset(y):
    return [y[0]-q,y[1],y[2]-q//2,y[3]+y[4],0]
