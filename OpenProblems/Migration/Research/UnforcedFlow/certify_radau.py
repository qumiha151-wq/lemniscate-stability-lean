"""Direct Arb residual of stitched dyadic Radau slabs, with an optional exact tail enclosure."""
from certify_residual import np,here,argparse,json,slab,arb,ctx
from fractions import Fraction as Q
from hashlib import sha256

def integers(left,right,A):
    def toints(ar,d):
        z=np.empty(ar.shape,dtype=object)
        for i,v in enumerate(ar.flat):
            x,b=float(v).as_integer_ratio();assert d%b==0;z.flat[i]=x*(d//b)
        return z
    nonzero=np.r_[left.flat,right.flat,A.ravel()]
    # Every nonzero binary64 is an integer times 2^(frexp exponent-53).
    both=np.r_[abs(nonzero.real),abs(nonzero.imag)];both=both[both!=0]
    D=1<<max(1,54-int(np.frexp(both)[1].min()))
    rows=[]
    for fun in (np.real,np.imag):
        l=toints(fun(left),D);r=toints(fun(right),D);tail=toints(fun(A),D)
        c0=(l+r)//2-tail[::2].sum(axis=0);c1=(r-l)//2-tail[1::2].sum(axis=0)
        rows.append(np.concatenate((c0[None],c1[None],tail),axis=0))
    return *rows,D
def tail_guard(R,I,D,h,K):
    full=[];tail=[];kt=R.shape[1]-1
    for cut in (0,K+1):
        z=[Q(0) for _ in range(5)]
        for k in range(cut,kt+1):
            re=R[:,k];im=I[:,k];m=1 if k==0 else 2
            for l,(x,y) in enumerate(zip(re,im)):
                a=m*(abs(int(x))+abs(int(y)))
                z[0]+=a*2*l*l;z[1]+=a*k;z[2]+=a*k*k;z[3]+=a*k**4;z[4]+=a
        vals=[v/D for v in z]
        if cut==0:full=vals
        else:tail=vals
    _,V,W,_,_=full;ds,v,w,k4,_=tail
    # The total degree-five terms are bounded by their first derivatives on the segment.
    dn=Q(5,2)*(2*V*W*v+V**2*w)+(W**2+V**4/2)*v+V*(2*W*w+2*V**3*v)
    return ds+h*(k4+dn)
def ceiling(q,D):
    return (q.numerator*D+q.denominator-1)//q.denominator
def run(src,tag,out,period,subindex,cut,bits):
    ctx.prec=bits;Dout=10**28;ma=json.loads((here/(src+'.json')).read_bytes());meta=json.loads((here/(tag+'.json')).read_bytes())
    a=meta['rows'][period]['sub'][subindex];f=here/(tag+'_slabs')/('s%03d.npz'%period);z=np.load(f);n=str(subindex)
    R,I,D=integers(z['left'+n],z['right'+n],z['tail'+n]);K=min(cut,R.shape[1]-1)
    h=Q(ma['knots'][period+1]-ma['knots'][period],ma['time_scale'])*(Q(*a['end'])-Q(*a['begin']))
    guard=tail_guard(R,I,D,h,K) if K+1<R.shape[1] else Q(0)
    values=slab(R[:,:K+1],I[:,:K+1],D,h,Dout)
    result=dict(source_sha256=sha256(f.read_bytes()).hexdigest(),period=period,sub=subindex,K=K,full_K=R.shape[1]-1,
          time_width=[h.numerator,h.denominator],certified_tail_W_upper=ceiling(guard,Dout),totals={k:v+ceiling(guard,Dout) for k,v in values.items()},rounding_denominator=Dout,arb_precision=bits)
    (here/(out+'.json')).write_text(json.dumps(result,indent=2));print('L2',result['totals']['L2']/Dout,'tail',float(guard),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('tag');p.add_argument('out');p.add_argument('period',type=int);p.add_argument('subindex',type=int)
    p.add_argument('--modes',type=int,default=100000);p.add_argument('--bits',type=int,default=128);a=p.parse_args();run(a.src,a.tag,a.out,a.period,a.subindex,a.modes,a.bits)

