"""Two free-elastic excursions at a circular end. Python-flint 0.9.0."""
from flint import ctx, arb as A, acb as C, acb_poly as P
ctx.prec=560
if not __debug__: raise RuntimeError("Run with assertions enabled")
S=50
r=C(A(-5)/4,A(7).sqrt()/4).sqrt()
rp=1/(4*r*r+5)
v=[C(1),r,r*r+A(3)/2,r*(r*r+A(3)/2)]
vp=[C(0),rp,2*r*rp,(3*r*r+A(3)/2)*rp-1]
def conj(z): return z.conjugate()
def chart(m):
    def init(w):return [P([]),P([conj(w),w])]
    h,u,f,g,dh,du,df,dg=map(init,v+vp)
    sq=[P([]),P([])]
    def prod(x,y,n):return sum((x[j]*y[n-j] for j in range(1,n)),P([]))
    for n in range(2,m+1):
        sq.append(prod(h,h,n))
        b=-(3*sq[n]+prod(h,sq,n))*C(.5)
        c=prod(h,g,n)
        d=-prod(h,f,n)
        db=-3*prod(h,dh,n)-3*prod(dh,sq,n)*C(.5)
        dc=prod(dh,g,n)+prod(h,dg,n)
        dd=-prod(dh,f,n)-prod(h,df,n)
        res=[[] for _ in range(8)]
        for j in range(n+1):
            l=r*j+conj(r)*(n-j)
            dl=rp*j+conj(rp)*(n-j)
            x=l*l+A(3)/2
            y=l*l+1
            inv=1/(x*y+A(1)/2)
            def sol(b,c,d):
                w=(d+y*b+l*c)*inv
                a=x*w-b
                return w,l*w,a,l*a-c
            w,q,a,e=sol(b[j],c[j],d[j])
            dw,dq,da,de=sol(db[j]-2*l*dl*w,dc[j]+w-dl*a,dd[j]-dl*e)
            for ar,w0 in zip(res,[w,q,a,e,dw,dq+dl*w,da,de]):
                ar.append(w0)
        for ar,w0 in zip([h,u,f,g,dh,du,df,dg],res):
            ar.append(P(w0))
    return h,u,f,g,dh,du,df,dg

def start(ch,x,tail):
    z0=C(*x)
    z=z0*(-r*S).exp()
    m=len(ch[0])-1
    pw=[z**j for j in range(m+1)]
    w=[C(0)]*16
    for n in range(1,m+1):
        for j in range(n+1):
            a=pw[j]*conj(pw[n-j])
            b=a*(j/z0+(n-j)/conj(z0))
            c=a*C(0,1)*(j/z0-(n-j)/conj(z0))
            for k in range(4):
                p=ch[k][n][j]
                w[k]+=a*p
                w[4+k]+=b*p
                w[8+k]+=c*p
                w[12+k]+=a*ch[4+k][n][j]
    w[0]+=1;w[2]+=A(1)/2;w[15]+=1
    assert A(1)/2<abs(z0)<A(101)/100 and abs(z)<A('0.00000065')
    assert m>=44
    assert all(a.imag.contains(0) for a in w)
    return [[q.real+tail for q in w[j:j+4]] for j in range(0,16,4)]

def dot(x,y,n):
    return sum((a*b for a,b in zip(x,y[n::-1])),A(0))
def step(Y,div,m,beta=3):
    T=[[[x] for x in col] for col in Y]
    k,u,f,g=T[0]
    sq=[]
    for j in range(m):
        q=1/(A(div)*(j+1))
        sq.append(dot(k,k,j))
        k.append(q*u[j])
        u.append(q*(f[j]-dot(k,sq,j)/2))
        f.append(q*dot(k,g,j))
        g.append(q*((A(1)/2 if j==0 else A(0))-dot(k,f,j)))
        for idx in range(1,len(T)):
            l,p,c,d=T[idx]
            l.append(q*p[j])
            p.append(q*(c[j]-3*dot(l,sq,j)/2))
            c.append(q*(dot(l,g,j)+dot(k,d,j)-(idx==beta and j==0)))
            d.append(q*(-dot(l,f,j)-dot(k,c,j)))
    return T
CENTERS=[
  [
    "-0.61106929474623029913720294023888347349223998377774121512111022209816163557118881375300355575759788047855546217970523996994181051353792183598206102",
    "-0.79149820189043124058453817450096665058673906981474882284465062080381321750263346672321072467882383664122168191920150880044359984595413139002375553"
  ],
  [
    "0.25927334834174553428018683190566162120186518167415486607669079841716631186312571499070427824923782653137807237535853003029746601647167523973516643",
    "-0.84783317334873478340669015691055593113800139534605443791849342881937156625321622179914295586854265656132403887198603868099203664131354442208403536"
  ]
]
ZERR=A('1e-77')
def cross(ch,x,box,with_normal=False):
    if box:x=[t+A(0,ZERR) for t in x]
    src=start(ch,x,tail=A(0,A('1e-132')))
    Y=([src[0]]+[[A(i==j) for j in range(4)] for i in range(4)]+[src[3]]) if box else [src[0]]
    m=169 if box else 218
    unit=10**9
    correction=A(10**15)/5**m
    err=A(0,correction)
    weights=[5**k for k in range(m+1)]
    hsum=A(0);dsum=A(0)
    for count,div in [(34,2),(8,4),(5,6),(3,12)]:
        for i in range(count*div):
            t=step(Y,div,m,5)
            for j,parts in enumerate(t):
                for a in parts:
                    scale=unit if j else 1
                    assert sum(abs(z) for z in a) <= 3*scale
                    assert sum(abs(z)*w for z,w in zip(a,weights)) < 100*scale
            if box:
                def cover(a):return a[0]+A(0,sum(abs(b) for b in a[1:]))+err
                k=cover(t[0][0]);u=cover(t[0][1])
                if k.contains(0):
                    assert u < -A('0.1')
                p=t[0][0][:]
                p[0]-=1
                hsum+=sum(a/(j+1) for j,a in enumerate(p))/div
                from flint import arb_poly
                dsum+=sum(a/(j+1) for j,a in enumerate((arb_poly(p)**2).coeffs()))/div
            Y=[[sum(L)+(unit if j else 1)*err for L in col] for j,col in enumerate(t)]

    if not box:
        assert max(map(abs,Y[0][1::2]))<A('1e-82')
        return Y[0]
    k,u,f,g=Y[0]
    def jet(y):
        return [sum(a*b for a,b in zip(y,col)) for col in zip(*Y[1:5])]
    x1,x2=jet(src[1]),jet(src[2])
    assert all(abs(t)<1000 for t in x1+x2)
    # The two rows of the shooting equation
    a,c=x1[1::2];b,d=x2[1::2]
    det=a*d-b*c
    assert abs(det)>A('.01')
    assert all(abs(h)<100 and h.rad()<A('1e-9') for h in [a,b,c,d])
    z=C(*x)
    H=[-x[1]*j+x[0]*l for j,l in zip(x1,x2)]
    W=[H[2],A(0),-H[0],A(0)]
    F=[A(0),f-k**3/2,A(0),A(1)/2-k*f]
    assert F[1]>1
    assert abs(F[1]*H[3]-F[3]*H[1])>A('.4')
    sig=2*sum(a*b for a,b in zip(W,Y[-1]))
    left=[sum(a*b for a,b in zip(W,col)) for col in Y[1:5]]
    w=[sum((-1)**i*a*b for i,(a,b) in enumerate(zip(v,left)))*(r*S).exp(),
       sum(a*b for a,b in zip(v,left))*(r*S).exp()]
    assert sig>A('.6') and sig<A('1')
    assert abs(w[0])<1 and abs(w[1])<A('.01')
    coeff=(w[0]+C(A(0,A('.003')),A(0,A('.003'))))/sig
    defect=2*dsum+A(0,A('.000001'))
    angle=2*hsum+A(0,A('.00003'))
    result=z,k,f,sig,coeff,defect,angle
    return result+(W,) if with_normal else result
def prove():
    ch=chart(44);rows=[]
    for label,center in zip("AB",CENTERS):
        x=list(map(A,center))
        cross(ch,x,False)
        data=cross(ch,x,True)
        rows.append(data)
    w,t=rows
    z,k,f,sig,c,d,h=w
    zz,kk,ff,ss,cc,dd,hh=t
    def within(x,lo,hi):
        assert A(str(lo)) < x < A(str(hi))
    within(k,-1.951,-1.950);within(kk,-1.696,-1.695)
    within(f,-.577,-.576);within(ff,-1.021,-1.020)
    within(d,17.2190,17.2191);within(dd,19.4832,19.4834)
    within(h,-6.9471,-6.9467);within(hh,-8.9432,-8.9428)
    within(sig,.675,.676);within(ss,.888,.889)
    p=c*zz;q=cc*z
    within(p.real,.97,1.01);within(p.imag,.21,.25)
    within(q.real,.85,.89);within(q.imag,-.01,.02)
    assert (p*conj(q)).imag>A('.16')
    h0=C(0,1)*conj(p+2*q)
    assert (-r*p*h0).real>2 and (-r*q*h0).real>2
    print("A: k in (-1.951,-1.950), defect in (17.2190,17.2191)")
    print("B: k in (-1.696,-1.695), defect in (19.4832,19.4834)")
    print("Both half-orbits cross zero once, both splittings exceed 0.6")
    print("Imaginary part of p times conjugate q exceeds 0.16")
if __name__=='__main__': prove()
