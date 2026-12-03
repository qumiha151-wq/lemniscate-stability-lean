"""Construct a time-polynomial periodic factorization for each whole path interval."""
from riccati_witness import np,here,json,argparse,solve_witness,potentials
from scipy.fft import dct
from numpy.polynomial.chebyshev import chebval
from math import ceil,log2,pi
def coeffs(R,I,D):return (R+1j*I)/D
def candidate(A,root,degree,delta):
    P=[]
    for x in np.cos(pi*np.arange(degree+1)/degree):
        a=chebval(x,A);trial=solve_witness(a,root,delta)
        if trial is None:return None
        P.append(trial)
    m=max(x.shape[1] for x in P);mat=np.zeros((len(P),3,m),complex)
    for j,r in enumerate(P):mat[j,:,:r.shape[1]]=r
    W=dct(mat,type=1,axis=0)/degree;W[[0,-1]]*=.5
    D=2**42
    return (np.rint(D*W.real)+1j*np.rint(D*W.imag))/D
def sample(A,root,W,delta,density=12):
    deg=A.shape[0]-1;N=1<<ceil(log2(2*max(4*(A.shape[1]-1),2*(W.shape[2]-1))+1))
    mins=[];err=[];wband=W.shape[2];k=np.arange(wband,dtype=float)
    for xi in np.cos(pi*np.arange(density+1)/density):
        a=chebval(xi,A);coeff=chebval(xi,W);p,q=potentials(a,N)
        c,b,z=N*np.fft.irfft(coeff,n=N,axis=1);dc,db,dz=N*np.fft.irfft(1j*k/root*coeff,n=N,axis=1)
        m0=1-q/root**4+dc-b*b;m1=-p/root**2+dz+2*b-z*z;cross=db+c-b*z
        mins.append(min(float((m0-abs(cross)).min()),float((m1-abs(cross)).min())))
        # Fourier Wiener norms enable continuous space, independent of point sampling.
        S=np.fft.rfft(np.stack((m0-delta,m1-delta,cross)),axis=1)/N
        norm=2*np.sum(abs(S),axis=1)-abs(S[:,0])-abs(S[:,-1])
        err.append(max(norm[:2])+norm[2])
    return min(mins),max(err)
def run(src,sp,out,resume=True):
    meta=json.loads((here/(src+'.json')).read_text());raw=np.load(here/(src+'.npz'));D=meta['spatial_scale'];S=meta['time_scale']
    spectral=json.loads((here/(sp+'.json')).read_text())['rows'];tsp=np.log([max(1e-18,s['t']) for s in spectral]);lsp=np.log([s['spectral_hi'] for s in spectral])
    dest=here/(out+'.json');folder=here/(out+'_witnesses');folder.mkdir(exist_ok=True)
    if resume and dest.exists():rows=json.loads(dest.read_text())['rows']
    else:rows=[]
    for i in range(len(rows),meta['slices']):
        A=coeffs(raw['r'+str(i)],raw['i'+str(i)],D)
        a,b=np.array(meta['knots'][i:i+2],dtype=float)/S
        base=np.exp(max(np.interp(np.log(np.maximum(1e-18,np.linspace(a,b,12))),tsp,lsp)))
        best=None
        for factor in (1.22,1.38,1.65,2.,2.6,3.3,4.5,6.,8.,12.,16.,24.,32.,48.,64.,96.,128.):
            root=ceil((base*factor)**.25*4096)/4096
            delta=.025
            for wp in (4,8):
                W=candidate(A,root,wp,delta)
                if W is None:break
                lower,werr=sample(A,root,W,delta)
                if werr<.017:break
            if W is not None and werr<.017:break
        if W is None:raise RuntimeError('no Riccati witness found on slab '+str(i))
        den=2**42;np.savez_compressed(folder/('s%03d.npz'%i),R=np.rint(W.real*den).astype('int64'),I=np.rint(W.imag*den).astype('int64'))
        rows.append(dict(i=i,root_num=round(root*4096),root_den=4096,witness_den=den,degree=wp,spatial_degree=W.shape[2]-1,
                         sampled_min=lower,sampled_wiener_error=werr,dt=b-a))
        rec=dict(source=src,rows=rows,integral=sum((r['root_num']/r['root_den'])**4*r['dt'] for r in rows),complete=i+1==meta['slices'],certified=False)
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(rec,indent=2));tmp.replace(dest)
        print(i,wp,factor,lower,werr,rec['integral'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('spectrum');p.add_argument('out');a=p.parse_args();run(a.src,a.spectrum,a.out)

