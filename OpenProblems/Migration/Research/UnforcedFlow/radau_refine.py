"""High-order Radau-IIA collocation proposals for refining the high-cost early residuals."""
from trajectory import here,np,json,argparse
from scipy.special import roots_jacobi,roots_legendre
from numpy.polynomial.legendre import legvander,legint,legval
from numpy.polynomial.chebyshev import chebval,chebder
from scipy.fft import dct
from math import ceil,log2
def lagrange(p):
    c=np.r_[(1+roots_jacobi(p-1,1,0)[0])/2,1.];M=legvander(2*c-1,p-1)
    coeff=np.linalg.inv(M);integ=legint(coeff,axis=0)/2;integ[0]-=legval(-1,integ)
    Q=legvander(2*c-1,p)@integ
    return c,Q,integ
def nonlinear(z,kw,n,k4,full=False):
    k=np.arange(n//2+1,dtype=float)
    v,w=n*np.fft.irfft(np.stack([1j*kw*z,-kw**2*z]),n=n,axis=-1)
    H=w*w-.5*v**4;hh=np.fft.rfft(H,n=n,axis=-1)/n;hh[...,0]=0;hh[...,1:]/=1j*k[1:]
    N=-2.5*v*v*w+v*(n*np.fft.irfft(hh,n=n,axis=-1))
    HA=np.fft.rfft(N,n=n,axis=-1)/n
    return HA if full else HA[...,:len(kw)]
def nodal(A,ts,beg,end,z0,K,p):
    c,Q,J=lagrange(p);L=(end-beg);kw=np.arange(K+1,dtype=float);k4=kw**4
    n=1<<(max(512,6*K+1)-1).bit_length();h=(ts[1]-ts[0])*L
    initial=np.array([chebval(2*(beg+L*t)-1,A) for t in c])
    z=np.zeros((p,K+1),complex);z[:,:min(A.shape[1],z.shape[1])]=initial[:,:min(A.shape[1],z.shape[1])]
    inv=np.linalg.inv(np.eye(p)[None]+Q[None,:,:]*(h*k4)[:,None,None])
    # Compute the increments with respect to the exact supplied start, so low time coefficients retain relative precision.
    force0=h*k4*z0
    lq=np.linalg.inv(Q);err=None
    for it in range(45):
        f=nonlinear(z,kw,n,k4)
        rhs=Q@(h*f-force0)
        v=np.einsum('kij,jk->ik',inv,rhs);zz=z0+v
        er=float(np.sqrt(2*np.sum(abs(zz-z)**2)))
        z=zz;err=er
        if er<3e-16:break
        if not np.isfinite(er) or er>10:raise ArithmeticError('Picard iteration failed')
    # The integrated Radau-stage increments define a degree-p time polynomial.
    # Convert only these increments, then add the initial coefficient.
    y=lq@v;grid=np.cos(np.pi*np.arange(p+1)/p)
    C=dct(legvander(grid,p)@J@y,type=1,axis=0)/p;C[[0,-1]]*=.5;C[0]+=z0
    return C,z[-1].copy(),dict(iterations=it+1,endpoint_change=err,h=h)
def defect(C,h):
    p,K=(j-1 for j in C.shape);n=1<<(max(256,10*K+1)-1).bit_length();kw=np.arange(K+1,dtype=float);k4=kw**4
    dd=2*chebder(C,axis=0);t,w=roots_legendre(5*p+1);eng=np.zeros(5*K+1)
    for s,wt in zip(t,w/2):
        a=chebval(s,C);N=nonlinear(a,kw,n,k4,True)[:5*K+1]
        y=-h*N;y[:K+1]+=chebval(s,dd)+h*k4*a;eng+=wt*(y.real*y.real+y.imag*y.imag)
    c=np.sqrt(eng);ids=np.arange(len(c));return dict(W=float(2*c.sum()-c[0]),L2=float(np.sqrt(2*eng.sum()-eng[0])),
       Hm2=float(2*np.sum(c/(1+ids.astype(float)**2))-c[0]),low16=float(2*c[:17].sum()-c[0]),exterior=float(2*c[K+1:].sum()))
def run(src,out,start,stop,K,p,sub):
    ma=json.loads((here/(src+'.json')).read_text());srcf=np.load(here/(src+'.npz'));rows=[];old=None;states={}
    for i in range(start,stop):
        A=(srcf['r'+str(i)]+1j*srcf['i'+str(i)])/ma['spatial_scale'];ts=np.array(ma['knots'][i:i+2],dtype=float)/ma['time_scale']
        if old is None:
            old=np.zeros(K+1,complex);a=chebval(-1,A);old[:min(len(a),K+1)]=a[:K+1]
        for j in range(sub):
            C,old,it=nodal(A,ts,j/sub,(j+1)/sub,old,K,p)
            q=defect(C,it['h']);rows.append(dict(i=i,sub=j,**it,**q));states['z'+str(i)+'_'+str(j)]=C
            print(i,j,it['iterations'],q,flush=True)
        dest=here/(out+'.json');doc=dict(source=src,K=K,p=p,sub=sub,rows=rows,total={k:sum(r[k] for r in rows) for k in ('W','L2','Hm2','low16','exterior')},rigorous=False)
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(doc,indent=2));tmp.replace(dest)
    np.savez_compressed(here/(out+'.npz'),**states)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--start',type=int,default=35);p.add_argument('--stop',type=int,default=38)
    p.add_argument('--modes',type=int,default=2048);p.add_argument('--degree',type=int,default=12);p.add_argument('--sub',type=int,default=2)
    a=p.parse_args();run(a.src,a.out,a.start,a.stop,a.modes,a.degree,a.sub)

