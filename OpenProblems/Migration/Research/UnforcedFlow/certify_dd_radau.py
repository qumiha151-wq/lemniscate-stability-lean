"""Continuum high-precision angular residual for the exact stitched Radau polynomials."""
from certify_closure_nodes import np,here,json,argparse,arb,ctx,ctypes,ptr,twiddle,pair
from functools import lru_cache
from fractions import Fraction as Q
from math import ceil,sqrt
from hashlib import sha256
native=ctypes.CDLL(str(here/'dd_defect.dll'))
stitch=native.dd_stitch;stitch.argtypes=[ctypes.c_int,ctypes.c_int,ptr,ptr,ptr,ptr];stitch.restype=None
recips=native.dd_reciprocals;recips.argtypes=[ctypes.c_int,ptr];recips.restype=None
node=native.dd_defect_node;node.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_int,ptr,ptr,ptr,ptr,ptr,ptr,ptr,ptr];node.restype=None
G=1.000000001
def up(x):return G*float(x)+1.e-190
def ceilout(x):return ceil(up(x)*1e28)
@lru_cache(None)
def reciprocal(n):
    v=np.empty((n,2));recips(n,v);return v
@lru_cache(None)
def rules(p):
    ret=[];ctx.prec=150
    for i in range(5*p+1):
        s,wgt=arb.legendre_p_root(5*p+1,i,True);T=[arb(1),s];DT=[arb(0),arb(1)]
        for k in range(2,p+1):T.append(2*s*T[-1]-T[-2]);DT.append(2*T[-2]+2*s*DT[-1]-DT[-2])
        ret.append((np.array([pair(x) for x in T]),np.array([pair(x) for x in DT]),up(float((wgt/2).upper()))))
    return ret
def one(l,r,t,F):
    p=len(t)+1;K=len(l)-1;assert l[0].imag==0 and r[0].imag==0 and np.all(t[:,0].imag==0)
    assert p<=24 and K<=8192
    n=1<<(max(256,10*K+1)-1).bit_length();C=np.empty((p+1,K+1,4))
    lv=np.ascontiguousarray(l).view(float);rv=np.ascontiguousarray(r).view(float);tv=np.ascontiguousarray(t).view(float)
    stitch(K,p,lv,rv,tv,C);k=np.arange(K+1,dtype=float)
    caps=np.sum(abs(C),axis=-1)*G+1e-190
    # Absolute endpoint/tail input to the exact stitching sums is <=3 times the
    # coefficient sum of the resulting polynomial (evaluate it at +-1).
    caps=(caps+1e-26*np.sum(caps,axis=0))*G
    ak=2*np.sum(caps,axis=0)*G;M,V,W,M4=[up(np.sum(ak*k**j)) for j in (0,1,2,4)]
    DT=up(4*np.sum(np.arange(p+1,dtype=float)[:,None]**2*caps))
    h=arb(F.numerator)/F.denominator;hh=np.array(pair(h));height=up(float(h.upper()))
    err=up(5e-22*(DT+(p+1)**2*M+height*(M4+V**2*W+V*W**2+V**5)))
    assert max(M4,W*W,V**4)<1.e50 and n<=131072
    rt=twiddle(n);ri=reciprocal(n);buf=np.empty((4,n,4));ss=np.empty((5*K+1,2));sq=np.zeros(len(ss))
    for wt,dwt,weight in rules(p):
        node(n,K,p,C,wt,dwt,hh,rt,ri,buf,ss);sq+=weight*(ss[:,0]**2+ss[:,1]**2)
    assert np.all(np.isfinite(sq));rms=np.sqrt(sq);idx=np.arange(len(rms),dtype=float)
    def weighted(w):
        # Positive and negative frequencies have equal magnitudes.
        return up(np.sum(w*rms)*2-w[0]*rms[0]+sqrt(up(2*np.sum(w*w)))*err)
    l2=up(sqrt(up(np.sum(sq)*2-sq[0]))+err)
    return dict(L2=ceilout(l2),W=ceilout(weighted(np.ones_like(idx))),Hm2=ceilout(weighted(1/(1+idx**2))),
                low16=ceilout(weighted((idx<=16).astype(float))),numerical_L2_error=ceilout(err),mesh=n)
def run(src,tag,out,lo,hi):
    ma=json.loads((here/(src+'.json')).read_bytes());meta=json.loads((here/(tag+'.json')).read_bytes());folder=here/(tag+'_slabs')
    dest=here/(out+'.json');end=min(hi,len(meta['rows']));data=dict(src=tag,scale=10**28,start=lo,stop=end,rows=[],complete=False,
        kernel_sha256=sha256((here/'dd_spectral.c').read_bytes()).hexdigest())
    if dest.is_file():
        old=json.loads(dest.read_bytes());assert all(old[p]==data[p] for p in ('src','start','stop','kernel_sha256'));data=old
    for i in range(lo+len(data['rows']),end):
        spec=folder/('s%03d.npz'%i);a=np.load(spec);row=meta['rows'][i];ss=[]
        for z in row['sub']:
            j=str(z['sub']);f=Q(ma['knots'][i+1]-ma['knots'][i],ma['time_scale'])*(Q(*z['end'])-Q(*z['begin']))
            val=one(a['left'+j],a['right'+j],a['tail'+j],f);ss.append(dict(sub=int(j),**val))
        data['rows'].append(dict(i=i,source_sha256=sha256(spec.read_bytes()).hexdigest(),sub=ss));data['complete']=i+1==end
        data['totals']={k:sum(v[k] for z in data['rows'] for v in z['sub']) for k in ('L2','W','Hm2','low16','numerical_L2_error')}
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(data,indent=2));tmp.replace(dest)
        print(i,sum(v['L2'] for v in ss)/1e28,data['totals']['L2']/1e28,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('tag');p.add_argument('output');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=10000)
    a=p.parse_args();run(a.src,a.tag,a.output,a.start,a.stop)

