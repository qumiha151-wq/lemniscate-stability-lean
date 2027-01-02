"""Validated initialization over a continuous range of angular rates.
Generate binary64 data only after checking the analytic chart bounds.
Requires python-flint 0.9.0 and assertions; see Rotation.zh.md.
"""
from flint import arb as A, acb as C, acb_series as S, acb_poly, ctx
from pathlib import Path
from struct import pack
from argparse import ArgumentParser
if not __debug__: raise RuntimeError("Enable assertions")
N=23
ctx.prec=192
ctx.cap=N+1

def patch(m):
    # m<96: d=1, -1<=B<=1/2.  96<=m<224: B=-1, 0<=d<=1.  m>=224: d=1, 1/2<=B<=5/2.
    assert 0<=m<352
    if m>=224:return (A(1),A(2*(m-224)+65)/128,A(1)/16,0)
    if m<96:return (A(1),A(2*m-127)/128,A(1)/16,0)
    return (A(2*(m-96)+1)/256,A(-1),A(1)/32,1)

def majorant(m):
    d,B,R,t=patch(m)
    roots=acb_poly([2*d*d,-B,A(5)*d/2,0,1]).roots(tol=2**-150)
    r,=[x for x in roots if x.real>0 and x.imag>0]
    zothers=[x for x in roots if abs(x-r)>0]
    assert len(zothers)==3
    D=d+t*R
    assert D<A('1.04') and abs(B)+(1-t)*R < A('2.56' if m>=224 else '1.07')
    for a in range(1,81):
        w=A(a)/1000
        gap=w
        for x in zothers:
            assert abs(r-x)>w
            gap*=abs(r-x)-w
        if gap>R*(abs(r)+w if not t else A('2.5')*(abs(r)+w)**2+4*d+2*R):break
    else:raise ValueError(m)
    assert r.real-w>A('0.25') and r.imag>w
    if m>=224:assert (24*(r.real-w)-max(1+3*d/2,abs(B)+R+d))*A('.24')>1

    # Bounds on the first N homogeneous parts, component by component.
    rad=A(1)/16
    seed=[A(0)]*4
    tab=[ [seed],[] ]
    wc=w*(2*abs(r)+w)
    a=[rad*(abs(r)+w),rad*(abs(r*r+A('1.5')*d)+wc+A('1.5')*R*t),
       rad*(abs(r*r+2*d)+wc+2*R*t)/(abs(r)-w)]
    tab[1]=[[rad]+a]*2
    sq=[[A(0)],[A(0)]*2]
    for n in range(2,N+1):
        sq.append([A(0)]*(n+1));tab.append([None]*(n+1))
        for j in range(n//2+1):
            s=u=c=f=A(0)
            for l in range(1,n):
                for h in range(max(0,l-n+j),min(j,l)+1):
                    k=tab[l][h][0];y=tab[n-l][j-h]
                    s+=k*y[0];u+=k*sq[n-l][j-h];c+=k*y[3];f+=k*y[2]
            sq[n][j]=sq[n][n-j]=s
            b=D*(3*s+u)/2;c*=D
            z=j*r+(n-j)*r.conjugate()
            dw=n*w
            lo=A(1)
            for x in roots:
                assert abs(z-x)>dw
                lo*=abs(z-x)-dw
            e=dw*(2*abs(z)+dw)
            lo-=R*(abs(z)+dw if not t else A('2.5')*(abs(z*z+A('1.6')*d)+e)+2*R)
            assert lo>0
            a=A('1.5')
            x=abs(z)+dw
            k=((abs(z*z+d)+e+R*t)*b+x*c+D*f)/lo
            p=((abs(B*z-d*d/2)+abs(B)*dw+R*(x if not t else d+R/2))*b+
               (abs(z*z+a*d)+e+a*R*t)*(x*c+D*f))/lo
            g=(f+p+D*k/2)/(abs(z)-dw)
            tab[n][j]=tab[n][n-j]=[k,x*k,p,g]
    for i in range(4):
        h=sum(y[i] for row in tab for y in row)
        assert h<A('.44' if m>=224 else '.26'),(m,i,h)
    return r

def row(m):
    d0,B0,R,t=patch(m)
    r=majorant(m)
    d=S([d0,R*t]);B=S([B0,R*(1-t)])
    v=S([r])
    for _ in range(5):
        v-=(v**4+5*d*v*v/2-B*v+2*d*d)/(4*v**3+5*d*v-B)
    def conj(x):return S([u.conjugate() for u in x.coeffs()])
    u=conj(v)
    first=[S([1]),v,v*v+3*d/2,-(v*v+2*d)/v]
    tab=[[],[list(map(conj,first)),first]]
    sq=[[],[S([])]*2]
    for n in range(2,N+1):
        sq.append([None]*(n+1));tab.append([None]*(n+1))
        for j in range(n//2+1):
            s=b=c=f=S([])
            for l in range(1,n):
                for h in range(max(0,l-n+j),min(j,l)+1):
                    k=tab[l][h][0];y=tab[n-l][j-h]
                    s+=k*y[0];b+=k*sq[n-l][j-h];c+=k*y[3];f-=k*y[2]
            sq[n][j]=s;sq[n][n-j]=conj(s)
            b=-d*(3*s+b)/2;c*=d
            z=v*j+u*(n-j)
            a=z*z
            k=((a+d)*b+z*c+d*f)/(a*a+5*d*a/2-B*z+2*d*d)
            p=(a+3*d/2)*k-b
            g=(f-p-d*k/2)/z
            x=[k,z*k,p,g]
            tab[n][j]=x;tab[n][n-j]=list(map(conj,x))
    # Fourier coefficients, normalized pitch argument in [-1/4,1/4].
    fw=[[S([]) for i in range(4)] for _ in range(N+1)]
    for n in range(1,N+1):
        for j in range((n+1)//2,n+1):
            for i in range(4):
                fw[2*j-n][i]+=tab[n][j][i]*((2 if 2*j!=n else 1)*A(2)**(-6*n))
    out=[];amps=[A(0)]*4; err=amps.copy();aa=amps.copy();au=amps.copy();uu=amps.copy()
    W=A(1)/4
    for n in range(N+1):
        for j in range(N+1):
            for part in ('real','imag'):
                for i in range(4):
                    x=getattr(fw[n][i][j],part)
                    if part=='imag' and n==0:assert x.contains(0)
                    y=float(x)
                    out.append(y)
                    c=(A(n)/8).exp()*W**j
                    err[i]+=abs(A(y)-x)*c
                    z=abs(A(y))*c
                    amps[i]+=z*(1+n+j);aa[i]+=z*(n*n);au[i]+=z*(4*n*j);uu[i]+=z*(16*j*(j-1))
    for i in range(4):
        assert amps[i]<A('.5') and err[i]<A('1e-16')
    for a in aa+au+uu:
        y=float(a)*1.00000001+1e-22
        assert a<A(y)<1
        out.append(y)
    return pack('<%dd'%len(out),*out)

def prepare(dest,jobs=1,extra=False):
    from multiprocessing import Pool
    assert ((A(1)/8).exp()/4)**24*A('.62')+(A(1)/4)**24*A('.62')/(1-A(1)/4)<A('5e-14')
    with Path(dest).open('wb') as f, Pool(jobs) as pool:
        for m,data in enumerate(pool.imap(row,range(224,352) if extra else range(224))):
            f.write(data)
            if m%32==31:print('patches',m+1,flush=True)
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--extra',action='store_true')
    args=parser.parse_args()
    if args.extra: prepare('plus.bin',args.jobs,True)
    else: prepare('rays.bin',args.jobs)
