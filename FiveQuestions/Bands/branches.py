"""Exact inequalities for integer Taylor models of the symmetric branch."""
from fractions import Fraction as Q
import sys
from pathlib import Path
from math import comb
from subprocess import check_output
from itertools import chain
from concurrent.futures import ThreadPoolExecutor

pi0,pi1=Q(314159265358979,10**14),Q(314159265358980,10**14)
def bern(h,q):
    den=10**9
    def root(a,b,d):
        check(d*d*b<a*den**2<(d+1)**2*b,'square root')
        return Q(d,den),Q(d+1,den)
    lo,hi=root(5,6,912870929)
    lm,lp=root(5,54,304290309)
    rm,rp=root(2,3,816496580)
    s=sum(Q(comb(4*j,2*j)*comb(2*j,j),4**(3*j)*9**j) for j in range(14))
    qm,qp=3*pi0*rm*s,3*pi1*rp*(s+Q(9,8*9**14))
    for x,y,z,r in [(lo,hi,Q(3739,4096),Q(1,8192)),(lm,lp,h,Q(7,65536)),(qm,qp,q,Q(7,2048))]:
        check(z-r<x<y<z+r,('Bernoulli',float(x),float(z),float(r)))
O=2**58
def check(ok,what):
    if not ok: raise ArithmeticError(what)
def val(row):
    return [Q(a,O) for a in row]
def combine(p,a,q,b):
    return [a*x+b*y for x,y in zip(p[:20],q[:20])]+[abs(a)*x+abs(b)*y for x,y in zip(p[20:],q[20:])]
def norm(p):
    return sum(map(abs,p))
def radius(p):
    return norm(p[4:10])+norm(p[10:])
def quadratic(p,w):
    return sum(a*x*y for a,(x,y) in zip(p[4:10],((w[i],w[j]) for i in range(3) for j in range(i,3))))
def peval(p,x):
    a,b,c=x
    return sum(z*t for z,t in zip(p,[1,a,b,c,a*a,a*b,a*c,b*b,b*c,c*c,
                  a**3,a*a*b,a*a*c,a*b*b,a*b*c,a*c*c,b**3,b*b*c,b*c*c,c**3]))
def cross_cost(P,R,U,T,i):
    u=U.copy()
    u[0]-=10
    X=combine(u,1/u[1],u,0)
    Y=combine(P,1,X,-P[1])
    Z=combine(R,1,X,-R[1])
    W=combine(T,1,X,-T[1])
    check(W[1:4]==[0]*3,'eliminated angle')
    forms=[X,Y,Z]
    for n,p in enumerate(forms):check(p[1:4]==[int(n==j) for j in range(3)],'zero')
    eta=max(map(radius,forms))
    check(max(abs(p[0])+radius(p) for p in forms)<Q(1,2),'crossing contraction')
    x=[Q(0)]*3
    for step in range(6):
        x=[Q(round((v-peval(p,x))*2**36),2**36) for p,v in zip(forms,x)]
    r=max(abs(peval(p,x))+p[20] for p in forms)/(1-eta)
    check(max(map(abs,x))<Q(1,2),'inside')
    d=-peval(W,x)
    e=W[20]+radius(W)*r
    a,b=(d-e)/pi1,(d+e)/pi0
    band=(661454137,661454140) if i==2038 else (602348614,602348617)
    check(band[0]<10**9*a<10**9*b<band[1],('cost crossing',i))
    print('Cost 160, angle in turns, endpoints divided by 10^9',*band)

anchors=[]
def check_series(lines,k):
    prev=None
    report={}
    def mark(name,v,i):
        if name not in report or v<report[name][0]:report[name]=(v,i)
    scale=4096
    for i in range(1600 if k==2 else -768 if k else -112,3265 if k==2 else 3841 if k else 969):
        n,h,q=map(int,next(lines).split())
        check(n==i,i)
        ph,pt=(8192,512) if k else (1024,256)
        dh,dt=(Q(1,16384),Q(1,512)) if k==2 else (Q(7,65536),Q(7,2048)) if k else (Q(1,512),Q(1,128))
        A,B,C,D,E,H=[val(map(int,next(lines).split())) for _ in range(6)]
        check(all(len(z)==21 and z[20]>=0 for z in [A,B,C,D,E,H]),'coefficient format')
        det=A[2]*B[3]-A[3]*B[2]
        P=combine(A,B[3]/det,B,-A[3]/det)
        R=combine(A,-B[2]/det,B,A[2]/det)
        check([P[2],P[3],R[2],R[3]]==[1,0,0,1],('inv',i))
        w=[Q(1),-P[1],-R[1]]
        eta=max(radius(P),radius(R))
        if prev is not None:
            for name,m0,m1,p,den,r in [('param',prev[0],h,P,ph,dh),('time',prev[1],q,R,pt,dt)]:
                mark("overlap "+name,r-abs(Q(m1-m0,O)+(-p[0]+p[1]/2)/den)-radius(p)/den,i)
        prev=h,q
        mark("available room",Q(1,2)-max(abs(p[0])+abs(p[1])/2+radius(p) for p in [P,R]),i)
        mark("tangent room",1-eta-max(map(abs,w[1:])),i)
        mark("curvature at second end",-C[0]-norm(C[1:4])/2-radius(C)-(Q(7,100) if k==2 else Q(4,5)),i)
        if k:mark('lambda',Q(h,O)-Q(1,2*ph),i)
        else:mark('initial support',Q(h,O)-Q(1,2*ph),i)
        def reduce(p):
            return combine(p,1,combine(P,p[2],R,p[3]),-1)
        def quaderr(p):
            r=[0,eta,eta]
            return sum(abs(c)*(abs(w[i])*r[j]+abs(w[j])*r[i]+r[i]*r[j]) for c,(i,j) in zip(p[4:10],((i,j) for i in range(3) for j in range(i,3))))
        acc=max(2*(abs(quadratic(p,w))+quaderr(p))+3*norm(p[10:]) for p in [P,R])/(1-eta)
        def diff(p,f=1):
            F=reduce(p)
            d=f*scale*F[1]
            e=abs(f)*scale*radius(F)
            d2=f*scale**2*2*quadratic(F,w)
            e2=abs(f)*scale**2*(3*norm(F[10:])+2*quaderr(F)+radius(F)*acc)
            return d,e,d2,e2
        m,rdd,mm,rrdd=diff(D)
        d,e,d2,e2=diff(E,16)
        z,wz,zz,wzz=diff(C)
        if k==0:
            if i==726:
                mark("above 1/6",D[0]-norm(D[1:4])/2-radius(D)-pi1/6,i)
            if i==932:
                mark("below 1/5",pi0/5-D[0]-norm(D[1:4])/2-radius(D),i)
            if i==968:
                mark('A energy high end',80-16*(E[0]+norm(E[1:4])/2+radius(E)),i)
            if i==860:anchors[:]=[Q(h,O),Q(q,O)]
            mark("angle slope",m-rdd,i)
            if i<=50:mark("end slope",z-wz,i)
            if i>=0:
                if i<=75:mark("energy convex",d2-e2,i)
                if i>=75:mark("energy slope",d-e,i)
            if i>=932:
                mark("end high",-1-C[0]-norm(C[1:4])/2-radius(C),i)
            if i==968:mark("angle high",D[0]-norm(D[1:4])/2-radius(D)-Q(629,1000),i)
        elif k==2:
            mark("angle increases",m-rdd,i)
            if i<=2350:mark('energy decreases',-d-e,i)
            if i>=2800:mark('energy increases',d-e,i)
            if 2350<=i<=2800:mark('energy convex over 200',d2-e2-200,i)
            if i in [1600,3264]:mark('cost ends',16*(E[0]-norm(E[1:4])/2-radius(E))-160,i)
            if i in (2038,3035):cross_cost(P,R,reduce(E),reduce(D),i)
            if i==2574:
                F=reduce(E)
                eps=max(abs(P[0])+P[20],abs(R[0])+R[20])/(1-eta)
                check(eps<Q(1,100),'centre')
                e1=F[20]+eps**2*norm(F[4:20])
                slope=16*scale*(abs(F[1])+F[20]+2*eps*norm(F[4:20]))
                check(16*(F[0]-e1)-slope**2/400>Q(15688227,10**5),'floor')
                check(16*(F[0]+e1)<Q(15688229,10**5),'ceiling')
        else:
            if i==1750:
                mark('B before summit',16*(E[0]-norm(E[1:4])/2-radius(E))-90,i)
            mark('negative terminal H',-H[0]-norm(H[1:4])/2-radius(H),i)
            if i==3739:bern(Q(h,O),Q(q,O))
            if i in (-512,1851):
                eps=max(abs(P[0])+P[20],abs(R[0])+R[20])/(1-eta)
                check(eps<Q(1,100),'centre')
                def center(p):
                    return p[0],p[20]+eps*norm(p[1:20])
                if i==-512:
                    c,e1=center(C)
                    r,s=-c-e1,-c+e1
                    u,e1=center(H)
                    lm,lp=Q(h,O)-eps/ph,Q(h,O)+eps/ph
                    qm,qp=Q(q,O)-eps/pt,Q(q,O)+eps/pt
                    a,b=anchors
                    check(r>1 and u+e1<0,'orientation')
                    for name,v1,v2,cc,dd in [('lambda',lm/s**2,lp/r**2,Q(860,4096),Q(1,8192)),
                                           ('H',(-u-e1)/s,(-u+e1)/r,a,Q(1,512)),
                                           ('Q',qm*r,qp*s,b,Q(1,128))]:
                        mark("join "+name,min(v1-cc,cc-v2)+dd,i)
                if i==1851:
                    f=reduce(D)
                    e1=f[20]+eps**2*norm(f[4:20])
                    slope=scale*(abs(f[1])+f[20]+2*eps*norm(f[4:20]))
                    check(-f[0]-e1>Q(234315137,10**9)*pi1,'peak low')
                    check(-f[0]+e1+slope**2*Q(2,5)<Q(234315142,10**9)*pi0,'peak high')
            if i<=-570:mark("end low",-1-C[0]-norm(C[1:4])/2-radius(C),i)
            if i>=3650:mark("end slope",-z-wz,i)
            if i<=3600:mark("energy slope",d-e,i)
            if i>=3600:mark("energy concave",-d2-e2,i)
            if i<=1750:mark("angle decreases",-m-rdd,i)
            if i>=2050:mark("angle increases",m-rdd,i)
            if 1750<=i<=2050:mark("angle convex over 1.25",mm-rrdd-Q(5,4),i)
            if i==-768:mark("angle low",D[0]-norm(D[1:4])/2-radius(D)+Q(58,100),i)
            if 1650<=i<=2050:mark("angle global low",D[0]-norm(D[1:4])/2-radius(D)+Q(74,100),i)
    check(next(lines,None) is None,'trailing lines')
    for name,(v,i) in report.items():print(name,i,round(float(v),10))
    check(all(v>0 for v,i in report.values()),'threshold')
def run(record):
    k,left,right=record
    return check_output([exe,str(k),str(left),str(right)],text=True).splitlines()

def rational_gaps():
    intervals=[(234315137,234315142),(602348614,602348617),(661454137,661454140)]
    den=10**9
    for q in range(1,15923):
        for a,b in intervals:
            check(((q*a+den-1)//den)*den>q*b,('fraction',q,a))
    print('All rational turns with denominator at most 15922 separated.')

if __name__=='__main__':
    exe=str(Path(sys.argv[1]).resolve())
    jobs=int(sys.argv[2]) if len(sys.argv)>2 else 4
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        groups=[]
        for k,(lo,hi) in enumerate([(-112,968),(-768,3840),(1600,3264)]):
            groups.append(pool.map(run,[(k,n,min(n+63,hi)) for n in range(lo,hi+1,64)]))
        for k,g in enumerate(groups):
            print("chart",k,flush=True)
            check_series(chain.from_iterable(g),k)
    rational_gaps()
