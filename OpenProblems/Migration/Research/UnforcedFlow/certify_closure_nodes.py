"""Enclose the true mean tangent of every exact dyadic Radau endpoint."""
from trajectory import np,here,json,argparse
from flint import arb,acb,ctx
from math import factorial,sqrt,ceil
from functools import lru_cache
import ctypes
from hashlib import sha256
ctx.prec=150
lib=ctypes.CDLL(str(here/'dd_spectral.dll'));ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
mean=lib.dd_mean_tangent;mean.argtypes=[ctypes.c_int,ptr,ptr,ptr,ptr,ptr];mean.restype=ctypes.c_int
def pair(v):
    h=float(v.mid());l=float((v-arb(h)).mid())
    assert abs(v-arb(h)-arb(l))<(1+abs(v))*arb(2)**-102
    return h,l
@lru_cache(None)
def twiddle(n):
    row=np.empty((n//2,4))
    for k in range(n//2):
        ang=arb(2*k)/n;co=ang.cos_pi();si=ang.sin_pi()
        row[k]=[*pair(co),*pair(si)]
    return row
@lru_cache(None)
def trig_constants():
    c=np.array([pair(arb((-1)**(j//2))/factorial(j)) for j in range(32)])
    return c,np.array(pair(arb.pi()/2))
def one(a):
    assert a[0].imag==0
    m=len(a)-1;k=np.arange(m+1,dtype=float)
    norm=float(2*np.sum(abs(a.real)+abs(a.imag))+1.e-100)*1.000000001;assert norm<1000
    slope=(2*np.sum(k*(abs(a.real)+abs(a.imag)))+1.e-100)*1.000000001
    sigma=arb(4)/m;expo=arb(float(slope))*arb(4).sinh()/m
    n=1<<(max(256,16*m+1)-1).bit_length()
    while True:
        tail=2*(expo-n*sigma).exp()/(1-(-n*sigma).exp())
        if tail<arb('1e-22'):break
        n*=2
    assert n<=262144 and np.all(np.isfinite(a))
    x=np.zeros((n,4),dtype=float);x[:m+1,0]=a.real;x[:m+1,2]=a.imag
    x[-m:,0]=a[1:][::-1].real;x[-m:,2]=-a[1:][::-1].imag
    c,hpi=trig_constants();res=np.zeros(4);assert mean(n,x,twiddle(n),c,hpi,res)
    re=arb(res[0])+arb(res[1]);im=arb(res[2])+arb(res[3])
    # The DD complex transform has relative normalized l2 error < 1e-26.
    # Pointwise sine/cosine are 1-Lipschitz in real input. The two DD
    # component means add at most n*1e-28 rounding plus the real Taylor tail.
    eta=arb('1e-26')*norm+arb('1e-25')*(1+norm)+arb('1e-28')*n+tail
    value=(re*re+im*im).sqrt()+2*eta
    upper=int((value.upper()*10**24).ceil().unique_fmpz())
    return upper,n,float(re),float(im)
def run(src,out):
    m=json.loads((here/(src+'.json')).read_bytes());folder=here/(src+'_slabs');dest=here/(out+'.json')
    if dest.is_file():z=json.loads(dest.read_bytes())
    else:z=dict(source=src,denominator=10**24,rows=[],kernel_sha256=sha256((here/'dd_closure_kernel.c').read_bytes()).hexdigest(),complete=False)
    for i in range(len(z['rows']),len(m['rows'])):
        row=m['rows'][i];a=np.load(folder/('s%03d.npz'%i));res=[]
        for j in range(row['count']):
            u,n,re,im=one(a['left'+str(j)]);res.append(dict(sub=j,upper=u,mesh=n,diagnostic_real=re,diagnostic_imag=im))
        z['rows'].append(dict(i=i,sub=res))
        if i+1==len(m['rows']):
            val,n,re,im=one(a['right'+str(row['count']-1)]);z['terminal']=val;z['complete']=m['complete']
        z['max_endpoint_upper']=max([s['upper'] for r in z['rows'] for s in r['sub']]+[z.get('terminal',0)])
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(z,indent=2));tmp.replace(dest)
        print(i,z['max_endpoint_upper']/1e24,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');a=p.parse_args();run(a.src,a.out)

