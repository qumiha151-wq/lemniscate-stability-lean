"""Periodic three-component square-completion witness at fixed path slices."""
from trajectory import here,np,json,argparse
from math import sqrt,ceil,log2,pi
import ctypes
native=None
if (here/"riccati_step.dll").is_file():
    native=ctypes.CDLL(str(here/"riccati_step.dll")).proposal
    ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
    native.argtypes=[ctypes.c_int,ctypes.c_double,ptr,ptr,ptr,ptr]
    native.restype=ctypes.c_int
def potentials(A,N):
    k=np.arange(len(A),dtype=float)
    v,w,j=N*np.fft.irfft(np.stack((1j*k*A,-k*k*A,-1j*k**3*A)),n=N)
    return 2.5*v*v,-(3*w*w+3.5*v*j+1.25*v**4)
def solve_witness(A,root,tol=.025):
    M=len(A)-1;N=1<<ceil(log2(max(512,2*M+4,40*root)));p,q=potentials(A,2*N)
    g=1-q/root**4-tol;h=-p/root**2-tol;ds=2*pi*root/N
    def advance(c,b,a):
        vals=np.empty((3,N))
        if native is not None:
            state=np.array([c,b,a]);ok=native(N,ds,g,h,state,vals)
            return (state,vals) if ok else (None,None)
        for ii in range(N,0,-1):
            i=ii%N;j=2*i;jn=(j-2)%(2*N);jc=(j-1)%(2*N)
            vals[:,i]=c,b,a
            u=g[j]-b*b;v=c-b*a;w=h[j]+2*b-a*a
            b2=b+ds/2*v;a2=a+ds/2*w;c2=c+ds/2*u
            u2=g[jc]-b2*b2;v2=c2-b2*a2;w2=h[jc]+2*b2-a2*a2
            b3=b+ds/2*v2;a3=a+ds/2*w2;c3=c+ds/2*u2
            u3=g[jc]-b3*b3;v3=c3-b3*a3;w3=h[jc]+2*b3-a3*a3
            b4=b+ds*v3;a4=a+ds*w3;c4=c+ds*u3
            u4=g[jn]-b4*b4;v4=c4-b4*a4;w4=h[jn]+2*b4-a4*a4
            c+=ds/6*(u+2*u2+2*u3+u4);b+=ds/6*(v+2*v2+2*v3+v4);a+=ds/6*(w+2*w2+2*w3+w4)
            if max(abs(c),abs(b),abs(a))>100:return None,None
        return np.array((c,b,a)),vals
    state=np.array((sqrt(2),1.,sqrt(2)))
    for i in range(14):
        old=state;state,vals=advance(*state)
        if state is None:return None
        if max(abs(old-state))<1e-12:break
    CBA=np.fft.rfft(vals,axis=1)/N;CBA[:,-1]=0
    # Snap normalized Fourier coefficients to an exact dyadic witness.
    D=2**45;CBA=(np.rint(CBA.real*D)+1j*np.rint(CBA.imag*D))/D
    spectral=np.sum((1+np.arange(CBA.shape[1])/root)*abs(CBA),axis=0);tail=np.r_[np.cumsum(spectral[::-1])[::-1],0.]
    cut=max(8,int(np.where(tail<1e-7)[0][0])-1)
    return CBA[:,:cut+1]
def check_grid(A,root,CBA):
    n=1<<ceil(log2(2*max(4*(len(A)-1),2*(CBA.shape[1]-1))+1))
    p,q=potentials(A,n);c,b,a=n*np.fft.irfft(CBA,n=n,axis=1)
    dc,db,da=n*np.fft.irfft(CBA*(1j*np.arange(CBA.shape[1])/root),n=n,axis=1)
    m0=1-q/root**4+dc-b*b;m1=-p/root**2+da+2*b-a*a;cross=abs(db+c-b*a)
    return float(min(np.min(m0-cross),np.min(m1-cross)))
def run(ref,spect,out):
    f=np.load(here/(ref+'.npz'));ac=f['angles'];sp=json.loads((here/(spect+'.json')).read_bytes());rows=[]
    for r in sp['rows']:
        i=r['i'];a=ac[i,:r['m']+1]
        for factor in (1.15,1.30,1.55,1.9,2.4,3.0):
            root=ceil((factor*r['spectral_hi'])**.25*2**12)/2**12
            cb=solve_witness(a,root);margin=check_grid(a,root,cb) if cb is not None else -10
            if margin>0.01:break
        rows.append(dict(i=i,t=r['t'],root=root,factor=factor,margin=margin,witness_modes=0 if cb is None else cb.shape[1]-1))
        t=np.array([j['t'] for j in rows]);z=dict(source=ref,rows=rows,pointwise_numeric=True,integral=float(np.trapezoid([j['root']**4 for j in rows],t)))
        dest=here/(out+'.json');tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(z,indent=2));tmp.replace(dest)
        print(i,factor,margin,z['integral'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ref');p.add_argument('spectrum');p.add_argument('out');a=p.parse_args();run(a.ref,a.spectrum,a.out)

