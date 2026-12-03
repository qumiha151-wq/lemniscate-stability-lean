"""Continuum-time residual with a rigorously bounded radix-two binary64 transform.

The slower certify_residual.py uses Arb instead throughout. This checker encloses
the exact same polynomial by a different algorithm and also encloses log scale.
"""
from trajectory import here, np, json, argparse
from functools import lru_cache
from math import ceil, sqrt, isfinite
from hashlib import sha256
from flint import arb, ctx

U=2.**-52
# Bounds on sums of nonnegative doubles, incl. array reductions (length <=131072).
GUARD=1.000000001
TINY=1.e-250
def up(x):
    return GUARD*float(x)+TINY
def l2(a):
    return up(sqrt(float(np.sum(a.real*a.real+a.imag*a.imag))))
def maxs(a):
    return up(float(np.max(abs(a.real)+abs(a.imag))))
def checked(a):
    if not np.all(np.isfinite(a)):raise ArithmeticError('non-finite intermediate')
    return a
@lru_cache(None)
def tables(n):
    bits=(n-1).bit_length();assert n==2**bits and n<=131072
    rev=np.zeros(n,dtype=int);q=np.arange(n)
    for j in range(bits):rev=(rev<<1)|(q&1);q>>=1
    roots=[];eps=2**-51
    for stage in range(1,bits+1):
        m=2**stage;inds=np.arange(m//2)
        # Use only table entries whose distance from each exact twiddle was proved.
        row=np.cos(2*np.pi*inds/m)+1j*np.sin(2*np.pi*inds/m)
        for j,z in enumerate(row):
            t=arb(2*j)/m
            if not abs(t.cos_pi()-arb(float(z.real)))+abs(t.sin_pi()-arb(float(z.imag)))<eps:
                midr=t.cos_pi();midi=t.sin_pi()
                row[j]=complex(float(midr.mid()),float(midi.mid()))
                assert abs(midr-arb(float(row[j].real)))+abs(midi-arb(float(row[j].imag)))<eps
        roots.append(row)
    return rev,roots
def transform(a,positive):
    n=len(a);rev,roots=tables(n);b=a[rev].astype(complex)
    for row in roots:
        m=len(row);c=b.reshape(-1,2*m);even=c[:,:m].copy()
        y=c[:,m:]*(row if positive else row.conjugate())
        c[:,:m]=even+y;c[:,m:]=even-y
    return checked(b if positive else b/n)
def spec_array(s,n):
    z=np.zeros(n,complex);m=len(s)-1;z[:m+1]=s
    if m:z[-m:]=s[1:][::-1].conjugate()
    return z
def physical(z,e):
    y=transform(z,True)
    return y,up(e+FFTERR*l2(z))
def back(y,e):
    n=len(y);q=transform(y,False)
    return q,up(e+FFTERR*l2(y)/sqrt(n))
def scale(z,a,extra=0.):
    y,e=z;r=y*a
    return r,up(abs(a)*e+(8*U*abs(a)+extra)*(e+l2(y)/sqrt(len(y))))
def add(z,v):
    a,e=z;b,f=v
    return a+b,up(e+f+8*U*(l2(a)+l2(b))/sqrt(len(a)))
def product(z,v):
    a,e=z;b,f=v;n=len(a)
    err=maxs(a)*f+maxs(b)*e+sqrt(n)*e*f+8*U*maxs(a)*l2(b)/sqrt(n)
    return checked(a*b),up(err)
# A radix-two butterfly with a twiddle of disc error < 2^-51 has
# Euclidean operator defect <= sqrt(2)*(16U+2^-51), including rounding of
# two real products/sums per component. At most 17 butterflies lie on a path.
FFTERR=2.e-13
@lru_cache(None)
def quad(p):
    out=[];ctx.prec=128
    for j in range(5*p+1):
        x,w=arb.legendre_p_root(5*p+1,j,True);A=[arb(1),x];B=[arb(0),arb(1)]
        for l in range(2,p+1):
            A.append(2*x*A[-1]-A[-2]);B.append(2*A[-2]+2*x*B[-1]-B[-2])
        def vec(row):
            z=np.array([float(v.mid()) for v in row])
            e=np.array([up(float(abs(v-arb(float(q))).upper())) for v,q in zip(row,z)])
            return z,e
        out.append((vec(A),vec(B),up(float((w/2).upper()))))
    return out
def combo(coeff,cap,weights):
    v,err=weights;n=len(v)
    result=np.sum(v[:,None]*coeff,axis=0)
    error=np.sum((err+(16*(n+1)*U)*(abs(v)+err))[:,None]*cap,axis=0)
    return result,error*GUARD+TINY
def indexcap(z,err,fac,n):
    k=abs(fac)
    tr=spec_array(z*fac,n)
    # Positive/negative Fourier pairs give at most twice the positive energy.
    e=l2(k*(err+8*U*(abs(z.real)+abs(z.imag))))*sqrt(2)
    return tr,up(e)
def qceil(x):
    assert isfinite(x) and 0<=x<1e150
    return ceil(up(x)*10**25)
def one(rr,ii,sc,D,num,den):
    h=num/den;dh=2*U*abs(h)+TINY;p=rr.shape[0]-1;m=rr.shape[1]-1
    n=1<<(10*m).bit_length();k=np.arange(m+1,dtype=float)
    coeff=(rr+1j*ii)/D;cap=(abs(coeff.real)+abs(coeff.imag))*GUARD+TINY
    ks=np.fft.fftfreq(n)*n;assert np.array_equal(ks,ks.round())
    inv=np.zeros(n,complex);inv[ks!=0]=1/(1j*ks[ks!=0])
    sq=np.zeros(5*m+1);en=0.;els=0.;scalar=0.
    for w,dw,wt in quad(p):
        z,err=combo(coeff,cap,w);dz,ed=combo(coeff,cap,dw)
        v=physical(*indexcap(z,err,1j*k,n));v2=product(v,v)
        a=physical(*indexcap(z,err,-k*k,n));a2=product(a,a)
        mixed=add(a2,scale(product(v2,v2),-.5));H,E=back(*mixed)
        anti=physical(H*inv,up(E+8*U*l2(H)))
        F=add(scale(product(v2,a),2.5),scale(product(v,anti),-1))
        linear=2*dz+h*k**4*z
        le=2*ed+abs(h)*k**4*err+(dh+32*U*abs(h))*k**4*(abs(z.real)+abs(z.imag))+32*U*(abs(dz.real)+abs(dz.imag))
        lin=physical(spec_array(linear,n),up(sqrt(2)*l2(le)))
        R,E=back(*add(lin,scale(F,h,dh)));R=R[:5*m+1]
        sq+=wt*(R.real*R.real+R.imag*R.imag);en+=wt*E*E
        dc,dcerr=combo(sc[:,0,None],GUARD*abs(sc[:,0,None])+TINY,dw)
        dl=2*dc[0]+h*H[0].real
        lerr=up(2*dcerr[0]+abs(h)*mixed[1]+abs(h)*FFTERR*l2(mixed[0])/sqrt(n)+
                (dh+16*U*abs(h))*abs(H[0].real)+16*U*abs(dc[0]))
        els+=wt*lerr*lerr;scalar+=wt*dl*dl
    u=np.sqrt(sq);err=up(sqrt(en))
    def W(ids,weights):
        g=np.where(ids==0,1.,2.)
        return up(float(np.sum(g*weights*u[ids]))+sqrt(float(np.sum(g*weights**2)))*err)
    ix=np.arange(len(u));full=ix.astype(float)*0+1
    avg=l2(np.r_[u[:0:-1],u])+err
    return dict(Wiener=qceil(W(ix,full)),L2=qceil(avg),low16=qceil(W(ix[:17],full[:17])),
                Wiener_Hminus2=qceil(W(ix,1/(1+ix.astype(float)**2))),
                beyond_reference=qceil(W(ix[m+1:],full[m+1:])),
                log_scale=qceil(up(sqrt(scalar)+sqrt(els))),numerical_L2_error=qceil(err))
def run(src,out,start,stop):
    assert np.finfo(float).eps==U and np.finfo(float).nmant==52
    meta=json.loads((here/(src+'.json')).read_bytes());fpath=here/(src+'.npz');raw=np.load(fpath);ts=meta['knots']
    dest=here/(out+'.json');end=min(meta['slices'],stop);hashcode=sha256(fpath.read_bytes()).hexdigest()
    ans=dict(reference_sha256=hashcode,start=start,stop=end,scale=10**25,rows=[],complete=False)
    if dest.is_file():
        old=json.loads(dest.read_text());assert all(old[k]==ans[k] for k in ['reference_sha256','start','stop','scale']);ans=old
    for i in range(start+len(ans['rows']),end):
        val=one(raw['r'+str(i)],raw['i'+str(i)],raw['s'+str(i)],meta['spatial_scale'],ts[i+1]-ts[i],meta['time_scale'])
        ans['rows'].append(dict(i=i,upper=val));ans['complete']=i+1==end
        ans['totals']={k:sum(q['upper'][k] for q in ans['rows']) for k in val}
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(ans,indent=2));tmp.replace(dest)
        print(i,{k:v/10**25 for k,v in val.items()},flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('reference');p.add_argument('output');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=100000)
    a=p.parse_args();run(a.reference,a.output,a.start,a.stop)

