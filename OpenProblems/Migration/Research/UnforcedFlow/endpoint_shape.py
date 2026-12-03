"""Continuous primitive extrema of the actual two-layer endpoint angle, independent of the height bridge."""
from certify_center import (here,np,arb,ctx,transform,spec_array,physical,back,real_sin,
                            up,U,l2,FFTERR)
from math import sqrt

def primitive(hi,lo,n=32768):
    ctx.prec=160
    z=np.zeros(max(len(hi),len(lo)),complex);z[:len(hi)]+=hi;z[:len(lo)]+=lo
    nz=np.flatnonzero((abs(z)>0))
    # Keep possible canceling pairs as well; the final coefficient can be
    # smaller than either input layer.
    last=max([0,*np.flatnonzero(hi!=0),*np.flatnonzero(lo!=0)])
    z=z[:last+1];m=max(1,last);assert 2*m<n
    a=np.zeros(len(z));a[:min(len(a),len(hi))]+=abs(hi[:len(a)].real)+abs(hi[:len(a)].imag)
    a[:min(len(a),len(lo))]+=abs(lo[:len(a)].real)+abs(lo[:len(a)].imag)
    a=a*1.00000001+1e-175
    e=up(32*U*l2(a))
    phys,es=physical(spec_array(z,n),e);v,ev=real_sin(phys.real);hat,eh=back(v,up(es+ev))
    k=np.fft.fftfreq(n)*n;mask=(k!=0)&(abs(k)<n/2)
    coeff=np.zeros(n,complex);coeff[mask]=hat[mask]/(1j*k[mask])
    grid=transform(coeff,True).real
    e1=up(2*(eh+16*U*l2(hat))+sqrt(n)*FFTERR*l2(coeff))
    sigma=arb(4)/m
    strip=sum((2*arb(float(i))*(j*sigma).sinh() for j,i in enumerate(a)),arb(0))
    slope=sum((2*j*arb(float(i)) for j,i in enumerate(a)),arb(0))
    tail=4*(strip-n*sigma/2).exp()/(1-(-sigma).exp())
    err=arb(e1)+tail;second=slope*(arb.pi()/n)**2/2
    return (arb(float(np.min(grid)))-err-second,arb(float(np.min(grid)))+err,
            arb(float(np.max(grid)))-err,arb(float(np.max(grid)))+err+second)

def section(tag,i,key):
    with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as f,np.load(here/(tag+'_slabs')/('s%03d.npz'%i)) as g:
        return primitive(f[key],g[key])
