"""Exact rational check of the two endpoint inequalities in Fourier.zh.md.

No special-function library or floating-point arithmetic is needed.
Run with Python 3.9 or later, in any working directory.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt

GRID = 10**8

def low(x):
    if not isinstance(x, Q) or x < 0:
        raise ArithmeticError(x)
    return Q(isqrt(x.numerator*GRID**2 // x.denominator), GRID)

def high(x):
    return low(x) + Q(1, GRID)

def preliminary():
    # J_n(sqrt(2)*x) = (x/sqrt(2))^n/n! times an alternating series.
    # For odd n, j() returns sqrt(2) times the partial sum.
    def j(x,n,end):
        x=Q(x)
        a=t=Q(1)
        for k in range(1,end+1):
            t*=-x*x/(2*k*(k+n))
            a+=t
        return a*(x*x/2)**(n//2)/factorial(n)*(x if n%2 else 1)
    tests=[
        j('1.39',2,7)>Q('.345'),
        j(2,4,8)<Q('.111'),
        j(2,3,8)**2<2*Q('.278')**2,
        j('1.76',3,8)**2<2*Q('.215')**2,
        j('1.76',0,8)<-Q('.042'),
        j('1.744',0,8)<-Q('.031')]
    for x,n,z,target in [(2,4,'.111','.04'), (2,3,'.278','.133'),
                         (Q('1.76'),3,'.215','.103')]:
        q=Q(x)**2/2
        # From n+2 on the absolute leading terms, with stride 2, have ratio < 1/20.
        m=n+2
        tests.append(2*((Q(z)/n)**2+q**m/(factorial(m)*m)**2*Q(400,399)) < Q(target)**2)
    b=sum(Q(comb(4*k,2*k)*comb(2*k,k),4**(3*k)*9**k) for k in range(9))
    b+=Q(9,8*9**9)
    K=Q(9)/Q('3.14160')
    tests.extend([(6*Q(4,9)*b**4-K)/8<Q('.077')**2,
                  K-Q('.077')**2>Q('1.69')**2,
                  Q(9)/Q('3.14159')<Q('1.70')**2])
    if not all(tests):
        raise ArithmeticError(tests)
    # Bounds for max sqrt((n-7-j)_+/(n^2-16)), n >= 5.
    # Check n below 50, then use 1/(n+4).
    # Positive and negative shifts, starting with zero. All bounds
    # are in ten-thousandths. The four pair sums give the cubic cost.
    for j,L in enumerate([1981,1831,1712,1616]):
        for k,top in [(j,L),(-j,[1981,2183,2500,3334][j])]:
            if Q(1,54)>Q(top,10000)**2 or not all(
                    n-7-k <= Q(top,10000)**2*(n*n-16) for n in range(5,50)):
                raise ArithmeticError(k)
    print("Preliminary bounds passed")

k1,k2=Q('1.06066'),Q('1.06067')
def sq(x): return x*x
def test_box(box,s,g,i,U):
    """Return True only for an empty box or a certified strict lower bound.

    U here is mu, not the unscaled energy. B bounds the squared amplitude b^2.
    All radicals are enclosed by integer square roots on a fixed grid.
    """
    (v,u),(c0,c),(d0,d)=box
    v=max(v,c0*c0+d0*d0)
    if v>u: return True
    c=min(c,high(u-d0*d0))
    d=min(d,high(u-c0*c0))
    a0=low(1-u)
    a=high(1-v)
    B=u-c0*c0-d0*d0
    b=high(B)
    B0=max(v-c*c-d*d,0)
    Y=min(B,sq(Q('.17')*d+Q('1.04')*B+Q('.46')*c0*c0+Q('.26')*d0*d0))
    w=i*b
    h=s*g*a
    # nonzero modes of P(P-f)
    M=[b*((1-s/2)*a+(1+s/2)*c+h/2)+w*a*Q('.708'),
       abs(1-s-s*g)*a*a/2+a*c+w*b*Q('.708'),
       (1-s/2)*a*b+w*c*Q('.708'),
       B/2+a*c+a*h/2, (1+s/2)*b*c+h*b/2, ((1+s)*c+h)*c/2]
    # Bounds for the fourth through ninth harmonics of P^3/2-3P^2 f/2
    R=[Q('.75')*(abs(1-2*s-2*s*g)*a*a*b+2*(a+h)*b*c+(1+2*s)*b*c*c)+Q('2.122')*w*(a*c+B/2),
       Q('.75')*((1-s)*a*B+abs(1-s-2*s*g)*a*a*c+(1+s)*a*c*c+h*a*a)+Q('2.122')*w*b*c,
       b*B/4+Q('1.5')*a*b*(c+h)+Q('1.061')*w*c*c,
       Q('.75')*(1+s)*(a*c*c+B*c)+Q('1.5')*h*(B/2+a*c),
       Q('.75')*(1+2*s)*b*c*c+Q('1.5')*h*b*c,
       (1+3*s)*c**3/4+Q('.75')*h*c*c]
    t=3*high(sum(x*x/(2*j+9) for j,x in enumerate(M)))+Q('.708')*d*d
    t+=Q('.75')*d*(Q('.398')*w+Q('.402')*(3-s)*a+Q('.422')*3*b+Q('.496')*((3+s)*c+h))
    G=1-U*d*d/6
    if G<=0:
        raise ArithmeticError("denominator")
    tail=(16-5*U/4+Q('.75')*U*d0*d0-U*U*t*t/(4*G))/s-U/(8*a0*s*s)-Q('.75')*U*g*a*a
    Z=U*high(sum(x*x for x in R))/s
    def lowerq(aa,zz,x,y):
        if aa<=0 or 2*aa*y<=zz:return y*(aa*y-zz)
        if 2*aa*x>=zz:return x*(aa*x-zz)
        return -zz*zz/(4*aa)
    q=lowerq(tail,Z,d0,d)
    # scalar low
    val=(1-u)*(U/2-1+Q('.75')*U*v+g*U*(1+2*v)/4)-U*a*(1+g*g/2)/4
    # The function increases in p because 4*p^3 > g.
    def angle(p,r):return U*p*p/2-g*(9-5*U/4+Q('.75')*U*r*r-U/(4*p))
    W=max(abs(angle(x,y)) for x in (a0,a) for y in (c0,c))
    F=9-5*U/4+Q('.75')*U*c0*c0-Q('.75')*U*g*a*a-U/(8*a0)
    q+=lowerq(F,a*W,c0,c)
    if i:
        P=i*U/s*(k1*(1-u)-2*k2*a*c)-U*i*i/(8*a0*s*s)
        q+=min(P*B0,P*B)
    q-=U*(1-v)*(Q('1.5')*g+k2*i/s)*Y
    if not isinstance(val+q,Q):
        raise ArithmeticError("non-rational bound")
    return val+q>GAP
GAP=Q(1,1000)

def main():
    preliminary()
    weights = [
        (Q('.138'), Q('.30'), Q('.40'), Q('.30'), 1),
        (Q('.30'),  Q('.54'), Q('.50'), Q('.25'), 0),
        (Q('.54'),  Q('.72'), Q(1), Q(0), 0)]
    for n,(r,h,s,g,i) in enumerate(weights):
        for U in (Q('2.87'),Q('4.0')):
            stack=[(((r*r,h*h),(Q(0),h),(Q(0),h)),0)]
            ct=depth=0
            while stack:
                box,j=stack.pop()
                depth=max(depth,j)
                ct+=1
                if test_box(box,s,g,i,U):continue
                if j>=50 or ct>2000000:raise ValueError(n,U,box,j,ct)
                k=max(range(3),key=lambda l:(box[l][1]-box[l][0])*([1/h,1,Q('1.5')][l]))
                x,y=box[k];m=(x+y)/2
                for p in [(x,m),(m,y)]:
                    stack.append((box[:k]+(p,)+box[k+1:],j+1))
            print(n+1,U,ct,(ct+1)//2,depth,flush=True)
if __name__=='__main__':main()
