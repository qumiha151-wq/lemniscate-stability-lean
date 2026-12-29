"""Finite integer tables for the two limit theorems in README.zh.md.

The mesh is chosen for proof of convergence. Exhaustive runs get large very
quickly. With no arguments run the small, deterministic consistency checks.
"""
from fractions import Fraction as F
from itertools import product
import sys

def nearest(num, den):
    """Nearest integer with ties down, including negative values."""
    assert den>0
    return (2*num+den-1)//(2*den)

def first_step(p,N):
    b,k,v,r,L=map(F,p)
    f,g=r,b*r
    y=(k,v,f,g,F(1),F(0),F(0),F(0))
    dy=(v,f-k**3/2,k*g-b,1-k*f,F(0),k,k*k,k)
    q=(a*N*N+L*d*N for a,d in zip(y,dy))
    return tuple(nearest(v.numerator,v.denominator) for v in q)

def orbit(p,N):
    """Yield pairs of integer state and denominator after each step."""
    assert N>0
    b,K,V,R,L=map(F,p)
    M=N*N
    Y=first_step(p,N)
    yield Y,M
    a,d=L.numerator,L.denominator*N
    u,z=b.numerator,b.denominator
    for j in range(1,N):
        k,v,f,g,c,s,B,D=Y
        # State units are M^-1. Round the increment before adding old integers.
        Y=(k+nearest(a*v,d),
           v+nearest(a*(2*f*M*M-k*k*k),2*d*M*M),
           f+nearest(a*(k*g*z-u*M*M),d*M*z),
           g+nearest(a*(M*M-k*f),d*M),
           c+nearest(-a*k*s,d*M),
           s+nearest(a*k*c,d*M),
           B+nearest(a*k*k,d*M),
           D+nearest(a*k,d))
        yield Y,M

def image(p,N):
    b,K,V,R,L=map(F,p)
    yield F(0),-R
    u,z=b.numerator,b.denominator
    for (k,v,f,g,c,s,B,D),M in orbit(p,N):
        x,y=c*g+s*f,s*g-c*f
        den=(u*u+z*z)*M*M
        yield F(z*(x*z+y*u),den),F(z*(y*z-x*u),den)

def residual(p,N):
    b,K,V,R,L=map(F,p)
    for Y,M in orbit(p,N):
        pass
    k,v,f,g,c,s,B,D=(F(y,M) for y in Y)
    return max(abs(k-K),abs(v-V),abs(f-R),abs(g-b*R),
               abs(c-1),abs(s),1-K*R,16*b*b-L*B+D*D),L*B

def grid(h,n):
    assert h>=40 and n>=1
    N=2**(2*n*n)
    eps=F(1,2**(n*n))
    def span(x,y):
        return [x+F(j,N)*(y-x) for j in range(N+1)]
    pos=span(0,h)
    signed=span(-h,h)
    nonzero=span(F(1,h),h)
    for p in product(pos,pos,signed,nonzero,nonzero):
        b,K,V,R,L=p
        if 1-K*R>eps or 16*b*b>h+2*eps:
            continue
        err,U=residual(p,N)
        if err<=eps and U<=h+eps:
            yield p,tuple(image(p,N))

def haus2(P,Q):
    def one(A,B):
        return max(min((x-a)**2+(y-b)**2 for a,b in B) for x,y in A)
    return max(one(P,Q),one(Q,P))

def transforms(N):
    for j in range(-N,N+1):
        den=N*N+j*j
        for sig in (-1,1):
            a,b=F(sig*(N*N-j*j),den),F(sig*2*N*j,den)
            for flip in (-1,1):
                yield a,b,flip

def distance2(P,Q,n):
    answer=None
    for a,b,f in transforms(2**(2*n*n)):
        T=[(a*x-b*f*y,b*x+a*f*y) for x,y in Q]
        d=haus2(P,T)
        if answer is None or d<answer:
            answer=d
        if d==0:
            break
    return answer

def counts(clouds,n):
    """C(h,n), A(h,n), P(h,n) on the list of clouds from grid(h,n)."""
    vertex=range(len(clouds))
    adj=[{i} for i in vertex]
    for i in vertex:
        for j in range(i):
            if distance2(clouds[i],clouds[j],n)<=F(1,2**(2*n)):
                adj[i].add(j)
                adj[j].add(i)
    seen=set()
    c=a=0
    pack=set()
    for i in vertex:
        if adj[i].isdisjoint(pack):
            pack.add(i)
        if i in seen:
            continue
        todo=[i]
        block={i}
        while todo:
            new=adj[todo.pop()]-block
            block.update(new)
            todo.extend(new)
        c+=1
        a+=int(any(adj[j]!=block for j in block))
        seen.update(block)
    return c,a,len(pack)

def dimension_estimate(p,n):
    """Eventually the exact maximal number of parameters under the energy cap."""
    if p<0 or n<=0:
        raise ValueError("Expected a nonnegative count and a positive depth")
    return sum(p*p > 1 << ((2*j+1)*n) for j in range(4))

def prefix(clouds,word,n):
    return any(all(distance2(D,W,n)<=(F(1,2**j)+F(1,2**n))**2
                   for j,W in enumerate(word,1)) for D in clouds)

def letter(h,j,mask):
    """Decode a nonempty subset by its binary characteristic function."""
    m=2**(j+1)
    w=4*h*m+1
    assert 0<mask and mask.bit_length()<=w*w
    result=[]
    while mask:
        r=mask & -mask
        a,b=divmod(r.bit_length()-1,w)
        result.append((F(a,m)-2*h,F(b,m)-2*h))
        mask-=r
    return tuple(result)

def check():
    for d in range(5):
        for c in (1,3,19):
            assert dimension_estimate(c*(1 << (20*d)),20)==d
    for j in range(4):
        v=1 << (2*j+1)
        assert dimension_estimate(v,2)==j
        assert dimension_estimate(v+1,2)==j+1
    from math import pi
    assert [nearest(j,2) for j in (-3,-2,-1,1,2,3)]==[-2,-1,-1,0,1,1]
    p=(F(1,8),F(9,8),F(-7,9),F(2,3),F(13,8))
    b,k,v,r,L=p
    y=k,v,r,b*r,F(1),F(0),F(0),F(0)
    N=16
    points=list(image(p,N))
    for j,(Y,M) in enumerate(orbit(p,N),1):
        k,v,f,g,c,s,B,D=y
        dy=v,f-k**3/2,k*g-b,1-k*f,-k*s,k*c,k*k,k
        q=[M*(w+L*z/N) for w,z in zip(y,dy)]
        assert tuple(nearest(w.numerator,w.denominator) for w in q)==Y
        y=tuple(F(i,M) for i in Y)
        k,v,f,g,c,s,B,D=y
        x0,y0=points[j]
        assert (x0-b*y0,y0+b*x0)==(c*g+s*f,s*g-c*f)
    A=((0,1),(1,2),(3,5))
    assert distance2(A,tuple((y,x) for x,y in A),1)==0
    assert distance2(((0,0),),((3,4),),1)==25
    clouds=[((F(x,8),0),) for x in (0,3,6,16)]
    assert counts(clouds,1)==(2,1,3)
    assert prefix(clouds,(((0,0),),((0,0),)),1)
    assert not prefix(clouds,(((0,0),),((0,2),)),1)
    assert letter(40,1,3)==((F(-80),F(-80)),(F(-80),F(-319,4)))
    # Independent consistency test only. No floating inputs to the tables.
    R=F(round(2**(-.25)*10**12),10**12)
    L=F(round(2*pi*float(R)*10**12),10**12)
    err,U=residual((0,1/R,0,R,L),2**16)
    assert err<F(1,100) and abs(U-4*pi*pi)<.01
    print('Integer Euler, orthogonal quotient, components, dimension, prefix and circle checks passed.')

if __name__=='__main__':
    if len(sys.argv)==1:
        check()
    else:
        h,n=map(int,sys.argv[1:])
        records=list(grid(h,n))
        print(len(records),'retained parameters')
        c,a,p=counts([D for _,D in records],n)
        print('C, A, P =',(c,a,p))
        print('D (finite estimate only) =',dimension_estimate(p,n))
