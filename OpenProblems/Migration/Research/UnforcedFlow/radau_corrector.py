"""Iterated-defect correction of stitched Radau polynomials, retaining distinct dyadic low parts."""
from certify_dd_radau import (here,np,ptr,ctypes,stitch,node,rules,twiddle,reciprocal,pair,
    arb,ctx,up,ceilout,Q,json,argparse)
from radau_refine import lagrange,legvander,dct,chebval
from normal_budget import seedpath,initial_coefficients
from math import sqrt,ceil

native=ctypes.CDLL(str(here/'dd_corrector.dll'))
combine=native.dd_combine
combine.argtypes=[ctypes.c_int,ptr,ptr,ptr]
combine.restype=None

def pad(src,p,K):
    cnt=src.shape[-1]
    out=np.zeros(src.shape[:-1]+(K+1,),dtype=complex)
    out[...,:min(K+1,cnt)]=src[...,:min(K+1,cnt)]
    if out.ndim==2:
        tmp=np.zeros((p-1,K+1),dtype=complex)
        tmp[:min(len(out),len(tmp))]=out[:min(len(out),len(tmp))]
        return tmp
    return out

def expand(triple,p,K):
    a,b,t=[pad(x,p,K) for x in triple]
    C=np.empty((p+1,K+1,4))
    stitch(K,p,a.view(float),b.view(float),t.view(float),C)
    return C

def basisvals(x,p):
    T=[arb(1),x]
    DT=[arb(0),arb(1)]
    for k in range(2,p+1):
        T.append(2*x*T[-1]-T[-2])
        DT.append(2*T[-2]+2*x*DT[-1]-DT[-2])
    return np.array([pair(q) for q in T]),np.array([pair(q) for q in DT])

def residual(C,h,nodes):
    p,K=(n-1 for n in C.shape[:2])
    n=1<<(max(256,10*K+1)-1).bit_length()
    rt=twiddle(n);ri=reciprocal(n);buf=np.empty((4,n,4));ss=np.empty((5*K+1,2))
    vals=[]
    H=np.array(pair(arb(h.numerator)/h.denominator))
    for W,dW in nodes:
        node(n,K,p,C,W,dW,H,rt,ri,buf,ss)
        vals.append(ss[:,0]+1j*ss[:,1])
    return np.array(vals)

def summary(C,h):
    p,K=(n-1 for n in C.shape[:2]);quad=rules(p)
    vals=residual(C,h,[(x,dx) for x,dx,_ in quad])
    sq=np.sum(np.array([w for _,_,w in quad])[:,None]*abs(vals)**2,axis=0)
    cap=1.00000001*(np.sum(abs(C),axis=-1)+1.e-26*np.sum(abs(C),axis=(0,2)))+1.e-175
    k=np.arange(K+1,dtype=float)
    M,V,W,M4=[up(2*np.sum(cap*k**i)) for i in (0,1,2,4)]
    DT=up(4*np.sum(np.arange(p+1,dtype=float)[:,None]**2*cap))
    analytic=up(5.e-22*(DT+(p+1)**2*M+float(h)*(M4+V**2*W+V*W**2+V**5)))
    raw=up(sqrt(up(2*np.sum(sq)-sq[0])))
    return dict(sampled_rms=raw,roundoff_allowance=analytic,continuous_L2=up(raw+analytic),
        exterior_rms=up(sqrt(up(2*sum(sq[K+1:])))))

def initial(hi,K):
    seed=json.loads(seedpath.read_bytes());x,y,d=initial_coefficients(seed)
    corr=np.zeros(K+1,complex)
    for k in range(len(x)):
        z=hi[k] if k<len(hi) else 0j
        corr[k]=complex(float(Q(int(x[k]),d)-Q.from_float(float(z.real))),
                        float(Q(int(y[k]),d)-Q.from_float(float(z.imag))))
    return corr

def correction(base,h,init,p,K,after):
    ctx.prec=160
    hi=expand(base,p,K)
    c,Qm,J=lagrange(p)
    oldp=len(base[2])+1
    oldK=len(base[0])-1
    H=expand(base,oldp,oldK)
    v0=residual(H,h,[basisvals(arb(float(2*t-1)),oldp) for t in c])
    f=np.zeros((p,K+1),complex);nc=min(K+1,v0.shape[1]);f[:,:nc]=v0[:,:nc]
    X=hi[:,:,0]+hi[:,:,1]+1j*(hi[:,:,2]+hi[:,:,3])
    k=np.arange(K+1,dtype=float);k4=k**4
    n=1<<(max(256,6*K+1)-1).bit_length()
    dk=np.arange(n//2+1,dtype=float)
    x=np.array([chebval(2*z-1,X) for z in c])
    v=n*np.fft.irfft(1j*k*x,n=n,axis=-1)
    w=n*np.fft.irfft(-k**2*x,n=n,axis=-1)
    def anti(a):
        b=np.fft.rfft(a,axis=-1)/n
        b[:,0]=0
        b[:,1:]/=1j*dk[1:]
        return n*np.fft.irfft(b,n=n,axis=-1)
    a0=anti(w*w-.5*v**4)
    inv=np.linalg.inv(np.eye(p)[None]+Qm[None,:,:]*(float(h)*k4)[:,None,None])
    rhs0=-f-float(h)*k4*init
    e=np.broadcast_to(init,(p,len(init))).copy()
    for j in range(45):
        v1=n*np.fft.irfft(1j*k*e,n=n,axis=-1)
        w1=n*np.fft.irfft(-k**2*e,n=n,axis=-1)
        d2=v1*(2*v+v1)
        d4=d2*(2*v*v+d2)
        a1=anti(w1*(2*w+w1)-.5*d4)
        dif=-2.5*(d2*w+(v*v+d2)*w1) + v1*a0 + (v+v1)*a1
        NH=(np.fft.rfft(dif,axis=-1)/n)[:,:K+1]
        de=np.einsum('kij,jk->ik',inv,Qm@(rhs0+float(h)*NH))
        new=init+de
        change=np.sqrt(2*np.sum(abs(new-e)**2))
        e=new
        if change<1e-27:break
    if not np.isfinite(change) or change>1e-22:
        raise ArithmeticError(f'correction iteration residual {change}')
    y=np.linalg.solve(Qm,de)
    grid=np.cos(np.pi*np.arange(p+1)/p)
    C=dct(legvander(grid,p)@J@y,type=1,axis=0)/p
    C[[0,-1]]*=.5
    end=e[-1].copy()
    if after<K:end[after+1:]=0
    triple=(init,end,C[2:].copy())
    lo=expand(triple,p,K);dst=np.empty_like(hi)
    combine((p+1)*(K+1),hi,lo,dst)
    return triple,summary(dst,h)

def run(start,stop,deg,ext,out):
    m=json.loads((here/'cheb_adapt.json').read_bytes())
    tag=json.loads((here/'radau_tight.json').read_bytes())
    target=here/(out+'_slabs');target.mkdir(exist_ok=True)
    dest=here/(out+'.json')
    rows=[];prev=None
    if dest.exists():
        report=json.loads(dest.read_bytes())
        assert (start,deg,ext)==(report['start'],report['degree'],report['extension'])
        rows=report['rows']
        if rows:
            i=rows[-1]['i']
            prev=np.load(target/('s%03d.npz'%i))['right1']
    basis=[max(192,32*ceil(tag['spatial_factor']*x/32)) for x in m['space_degree']]
    assert all(z['K']==basis[z['i']] for z in tag['rows'])
    Ks=[32*ceil(z*ext/32) for z in basis]
    for i in range(start+len(rows),stop):
        K=Ks[i];row=tag['rows'][i];state={};info=[]
        with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as data:
            for j,z in enumerate(row['sub']):
                key=str(j);base=[data[n+key] for n in ('left','right','tail')]
                if prev is None:
                    prev=initial(base[0],K) if i==0 else np.zeros(K+1,complex)
                left=pad(prev,deg,K)
                h=Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])*(Q(*z['end'])-Q(*z['begin']))
                after=Ks[i+1] if j==len(row['sub'])-1 and i+1<len(Ks) else K
                triple,rec=correction(base,h,left,deg,K,after)
                prev=triple[1]
                for n,part in zip(('left','right','tail'),triple):state[n+key]=part
                info.append(rec);print(i,j,rec,flush=True)
        np.savez_compressed(target/('s%03d.npz'%i),**state)
        rows.append(dict(i=i,K=K,sub=info))
        temp=dest.with_suffix('.tmp')
        temp.write_text(json.dumps(dict(start=start,degree=deg,extension=ext,rows=rows,
            isolated_initial_correction=start!=0,reference_only=True),indent=2))
        temp.replace(dest)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out');p.add_argument('--start',default=0,type=int);p.add_argument('--stop',default=1,type=int)
    p.add_argument('--degree',default=16,type=int);p.add_argument('--extension',default=1.,type=float)
    a=p.parse_args();run(a.start,a.stop,a.degree,a.extension,a.out)
