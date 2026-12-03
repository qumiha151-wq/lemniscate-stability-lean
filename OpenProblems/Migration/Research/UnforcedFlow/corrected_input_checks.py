"""Uniform preconditions on every high/low polynomial for the double-double arithmetic audit."""
from geometric_load import np,bounds,up

def verify(base,low):
    for a,b,t in (base,low):
        assert a.ndim==b.ndim==1 and t.ndim==2 and a.shape==b.shape and t.shape[1]==len(a)
        assert a.dtype==b.dtype==t.dtype==np.complex128
        assert np.all(np.isfinite(a)) and np.all(np.isfinite(b)) and np.all(np.isfinite(t))
        assert a[0].imag==b[0].imag==0 and np.all(t[:,0].imag==0)
    p=max(len(base[2]),len(low[2]))+1;K=max(len(base[0]),len(low[0]))-1
    n=1<<(max(256,10*K+1)-1).bit_length()
    assert p<=24 and K**4<=2**53 and n<=131072
    cap=np.zeros(K+1)
    for triple in (base,low):
        c=bounds(*triple);cap[:len(c)]+=c
    k=np.arange(K+1,dtype=float);M,V,W,M4=[up(2*np.sum(cap*k**j)) for j in (0,1,2,4)]
    dt=up(2*p*p*M)
    H=up(W**2+.5*V**4)
    nonlinear=up(2.5*V**2*W+2*V*H)
    mx=max(M,V,W,M4,dt,H,nonlinear,V**4)
    assert mx<1.e35
    return mx
