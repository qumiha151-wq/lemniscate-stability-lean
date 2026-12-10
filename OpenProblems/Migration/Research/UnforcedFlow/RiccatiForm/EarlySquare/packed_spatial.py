"""Exact spatial Laurent products with a coefficient bound and centered radix digits."""
import ctypes as ct
from ctypes.util import find_library
from functools import lru_cache
from pathlib import Path
import os

@lru_cache
def backend():
    candidates=[os.environ.get("GMP_LIBRARY"),find_library("gmp"),"C:/Program Files/Git/mingw64/bin/libgmp-10.dll"]
    for p in candidates:
        if not p:continue
        try:lib=ct.CDLL(p);break
        except OSError:continue
    else:return None
    P=ct.c_void_p;S=ct.c_size_t;I=ct.c_int
    g={}
    for n,signature in dict(init=[P],clear=[P],mul=[P,P,P],import_=[P,S,I,S,I,S,P],export=[P,ct.POINTER(S),I,S,I,S,P]).items():
        f=getattr(lib,"__gmpz_"+n.rstrip("_"));f.argtypes=signature;f.restype=None;g[n]=f
    return g

def mul(a,b):
    if not a or not b:return 0
    g=backend()
    if not g:return a*b
    x,y,z=(ct.create_string_buffer(32) for _ in range(3))
    for w in (x,y,z):g["init"](w)
    try:
        ab=abs(a).to_bytes((a.bit_length()+7)//8,"little");bb=abs(b).to_bytes((b.bit_length()+7)//8,"little")
        g["import_"](x,len(ab),-1,1,0,0,ab);g["import_"](y,len(bb),-1,1,0,0,bb)
        g["mul"](z,x,y);out=ct.create_string_buffer(len(ab)+len(bb));n=ct.c_size_t()
        g["export"](out,ct.byref(n),-1,1,0,0,z)
        prod=int.from_bytes(out.raw,"little");return -prod if (a<0)!=(b<0) else prod
    finally:
        for w in (x,y,z):g["clear"](w)

def gaussian(x,y):
    a,b=x;c,d=y
    if x is y:return mul(a+b,a-b),2*mul(a,b)
    ac=mul(a,c);bd=mul(b,d)
    return ac-bd,mul(a+b,c+d)-ac-bd

def square_at(z,n):
    r=i=0
    for k in range(max(1-len(z),n-len(z)+1),min(n//2,len(z)-1)+1):
        u,v=gaussian(z[abs(k)],z[abs(n-k)])
        f=1 if 2*k==n else 2;r+=f*u;i+=f*v
    return r,i

def pack(row,K,width):
    buffers=[bytearray(width*(2*K+1)) for _ in range(4)]
    for k,pair in row.items():
        a=width*(K+k)
        for c,z in enumerate(pair):
            buffers[2*c+(z<0)][a:a+width]=abs(z).to_bytes(width,"little")
    nums=[int.from_bytes(s,"little") for s in buffers]
    return nums[0]-nums[1],nums[2]-nums[3]

def exact_residual(v,w,h,K,D0,D1,DH,D,B,inspect_slice=None):
    total=lambda a:sum((1 if j==0 else 2)*sum(abs(r)+abs(s) for r,s in f.values()) for j,f in enumerate(a))
    top=29*(D//D0)*total(v)**4+(D//D1)*total(w)**2+(D//DH)*total(h)**2+abs(int(B*D))
    width=(top.bit_length()+2+7)//8
    bits=8*width
    v,w,h=([pack(f,K,width) for f in z] for z in (v,w,h))
    v2=[square_at(v,n) for n in range(2*len(v)-1)]
    radix=1<<bits;H=radix//2;mask=radix-1;bias=H*(((1<<(bits*(8*K+1)))-1)//mask)
    def norm(z):
        x=z+bias
        assert x>=0 and x.bit_length()<=bits*(8*K+1)
        flags=(x&bias)>>(bits-1);selected=x&(mask*flags)
        return (2*(selected-H*flags)-z)%mask
    subtotals=[0,0]
    for n in range(max(2*len(v2)-1,2*len(h)-1)):
        a=square_at(v2,n);b=square_at(w,n);e=square_at(h,n)
        coeff=[29*(D//D0)*a[j]+(((D//D1)*b[j]+(D//DH)*e[j])<<(bits*2*K)) for j in (0,1)]
        if n==0:coeff[0]-=int(B*D)<<(bits*4*K)
        if inspect_slice is not None:
            inspect_slice(n,coeff,bits,bias)
        for k in (0,1):
            subtotals[k]+=(1 if n==0 else 2)*norm(coeff[k])
    assert sum(subtotals)<=top<mask
    return tuple(subtotals)
