"""Fixed-point FLINT convolution and exact-degree quadrature for a two-layer Radau residual."""
from arb_corrector import here,raw,ctx,json,np,Q
from flint import arb,fmpz_poly
from math import sqrt,ceil
import argparse
from time import monotonic

def up(x):
    return 1.00000001*float(x)+1e-170

def padded_poly(ar):
    # The first column is zero frequency in the one-sided source representation.
    rr,ii=(list(map(int,a)) for a in ar)
    return (fmpz_poly(rr[:0:-1]+rr),fmpz_poly([-z for z in ii[:0:-1]]+ii))

def mul(a,b):
    ar,ai=a;br,bi=b
    rr=ar*br;ii=ai*bi
    return rr-ii,(ar+ai)*(br+bi)-rr-ii

def square(a):
    r,i=a
    return (r+i)*(r-i),2*r*i

def weight(a,k):
    return a.derivative().left_shift(1)-k*a

def scaled(a,b):
    return a[0]//b,a[1]//b

def diffpower(a,k,n):
    r,i=a
    for j in range(n):
        r,i=-weight(i,k),weight(r,k)
    return r,i

def coeffs(g,n):
    z=g.coeffs()
    return z+[0]*(n-len(z))

def primitive(a,m):
    r,i=a
    ks=range(-m,m+1)
    return (fmpz_poly([y//k if k else 0 for y,k in zip(coeffs(i,2*m+1),ks)]),
            fmpz_poly([-x//k if k else 0 for x,k in zip(coeffs(r,2*m+1),ks)]))

def fixedweights(p,bits):
    den=2**bits
    def approx(x):
        v=int((x.mid()*den).floor().unique_fmpz())
        assert abs(x-arb(v)/den)<arb(2)/den
        return v
    for j in range(5*p+1):
        t,w=arb.legendre_p_root(5*p+1,j,True)
        T=[arb(1),t];d=[arb(0),arb(1)]
        for l in range(2,p+1):
            T.append(2*t*T[-1]-T[-2])
            d.append(2*T[-2]+2*t*d[-1]-d[-2])
        yield list(map(approx,T)),list(map(approx,d)),up(float((w/2).upper()))

def guard(re,im,L,h,F):
    p=len(re)-1;K=re.shape[1]-1
    norm=abs(re)+abs(im)
    cap=norm.sum(axis=0)
    M,V,W=[up(sum(int(c)*(1 if j==0 else 2)*j**n for j,c in enumerate(cap))/L) for n in (0,1,2)]
    rnd=lambda k:up(2*(2*k+1)/F)
    a=up(2*M/F+rnd(K))
    dv=up(K*a);dw=up(K*K*a)
    v2=up((2*V+dv)*dv+rnd(2*K))
    mix=up((2*W+dw)*dw+.5*(2*V**2+v2)*v2+rnd(4*K))
    anti=up(mix+rnd(4*K))
    N=up(2.5*((V*V+v2)*dw+W*v2)+dv*(W*W+.5*V**4)+(V+dv)*anti+rnd(5*K))
    return up(2*a+up(float(h))*(K**4*a+N))

def one(re,im,L,h,bits):
    p=len(re)-1;K=re.shape[1]-1
    PP=[padded_poly(row) for row in zip(re,im)]
    F=2**bits
    # Fixed-point flooring can break exact conjugate symmetry. Duplicating
    # the computed positive-frequency errors costs at most sqrt(2) in L2.
    err=up(2*guard(re,im,L,h,F))
    energy=np.zeros(5*K+1)
    for T,DT,wgt in fixedweights(p,bits):
        def evaluate(W):
            return tuple(sum((z[t]*v for z,v in zip(PP,W)),fmpz_poly([]))//L for t in (0,1))
        A=evaluate(T);At=evaluate(DT)
        V=diffpower(A,K,1);W=diffpower(A,K,2);A4=diffpower(W,K,2)
        V2=scaled(square(V),F)
        W2=square(W);V4=square(V2)
        H=tuple((2*q.left_shift(2*K)-c)//(2*F) for q,c in zip(W2,V4))
        U=primitive(H,4*K)
        part=mul(V2,W);vd=mul(V,U)
        N=tuple((2*b-5*x.left_shift(2*K))//(2*F) for x,b in zip(part,vd))
        # Subtract the linear and nonlinear pieces as exact integers.
        R=tuple((2*h.denominator*x+h.numerator*y).left_shift(4*K)-h.numerator*n
                for x,y,n in zip(At,A4,N))
        parts=[np.array(list(map(float,coeffs(q,10*K+1)[5*K:])),dtype=float)/(F*h.denominator) for q in R]
        energy+=wgt*(parts[0]**2+parts[1]**2)
    rms=np.sqrt(energy);k=np.arange(len(rms),dtype=float)
    def norm(w):
        return up(2*np.sum(w*rms)-w[0]*rms[0]+sqrt(up(2*np.sum(w*w)))*err)
    bands=[]
    for left,right in zip((0,1,8,32,128,512,2048,8192),(1,8,32,128,512,2048,8192,5*K+1)):
        ix=(left<=k)&(k<right)
        if np.any(ix):
            bands.append(dict(low=left,high=min(right,5*K+1),
                         rms=up(sqrt(up(2*np.sum(energy[ix])-(energy[0] if left==0 else 0)))+err)))
    return dict(L2=up(sqrt(up(2*energy.sum()-energy[0]))+err),W=norm(np.ones_like(k)),
                W128=norm(1+k/128),Hm2=norm(1/(1+k*k)),low16=norm((k<=16).astype(float)),
                beyond=norm((k>K).astype(float)),fixed_point_error=err,bands=bands)

def run(low,i,j,bits):
    ctx.prec=bits+80
    beg=monotonic()
    re,im,D,source=raw('radau_tight',low,i,j)
    base=json.loads((here/'cheb_adapt.json').read_bytes())
    tag=json.loads((here/'radau_tight.json').read_bytes())['rows'][i]['sub'][j]
    h=Q(base['knots'][i+1]-base['knots'][i],base['time_scale'])*(Q(*tag['end'])-Q(*tag['begin']))
    result=one(re,im,D,h,bits)
    res=dict(low=low,i=i,j=j,input_sha256=source,bits=bits,bounds=result,elapsed_seconds=monotonic()-beg)
    (here/(low+'_integer_%d_%d.json'%(i,j))).write_text(json.dumps(res,indent=2))
    print(res,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('low');p.add_argument('i',type=int);p.add_argument('j',type=int);p.add_argument('--bits',type=int,default=168)
    a=p.parse_args();run(a.low,a.i,a.j,a.bits)
