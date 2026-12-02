"""Full-time Fourier Galerkin linearized block propagation and multiple-shooting conditioning."""
import argparse,json,time
from trajectory import np,here
from scipy.signal import fftconvolve
from scipy.linalg import expm,svdvals
def lookup(p,idx):
    n=(len(p)-1)//2
    return np.where(abs(idx)<=n,p[np.clip(idx+n,0,2*n)],0)
def conv(a,b):return fftconvolve(a,b)
def padded(a,n):
    q=(n-len(a))//2
    return np.pad(a,(q,q))
def matrix(coeff,K,tail_relative=1e-13):
    maxmode=len(coeff)-1;k=np.arange(maxmode+1)
    measure=k*k*abs(coeff);tail=np.r_[np.cumsum(measure[::-1])[::-1],0.]
    M=max(1,min(maxmode,int(np.where(tail<max(1e-25,tail_relative*tail[0]))[0][0])-1))
    a=np.r_[coeff[M:0:-1].conj(),coeff[:M+1]]
    kk=np.arange(-M,M+1);v=1j*kk*a;w=-kk**2*a
    v2=conv(v,v);v3=conv(v2,v);v4=conv(v2,v2);W2=conv(w,w);mix=padded(W2,len(v4))-.5*v4
    rr=np.arange(-4*M,4*M+1);H=np.zeros_like(mix);H[rr!=0]=mix[rr!=0]/(1j*rr[rr!=0])
    A=H-5*padded(conv(v,w),len(H));B=-2.5*v2
    js=np.arange(-K,K+1);diff=js[:,None]-js
    r=np.arange(-M-K,M+K+1);r=r[r!=0]
    j=js[None,:]
    direct=-np.diag(js.astype(float)**4)+1j*j*lookup(A,diff)-j*j*lookup(B,diff)
    D=lookup(v,js[:,None]-r[None,:])/(1j*r)
    inner=-2*j*j*lookup(w,r[:,None]-j)-2j*j*lookup(v3,r[:,None]-j)
    return direct+D@inner,M,float(tail[M+1])
