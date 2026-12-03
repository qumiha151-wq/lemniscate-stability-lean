"""Build a stitched causal Radau angular reference with shared exact endpoint data."""
from radau_refine import *
from certify_jumps import start as initial_coefficients
from trajectory import seedpath
from fractions import Fraction
def resize(x,K):
    y=np.zeros(K+1,complex);u=min(K+1,len(x));y[:u]=x[:u];return y
def complete(left,right,tail):
    # During certification these two sums are taken in exact dyadic arithmetic.
    c=np.empty((len(tail)+2,len(left)),complex);c[2:]=tail
    c[0]=(left+right)/2-tail[::2].sum(axis=0);c[1]=(right-left)/2-tail[1::2].sum(axis=0)
    return c
def scalar(c,h,init):
    p,K=(a-1 for a in c.shape);nodes,Q,J=lagrange(p);k=np.arange(K+1,dtype=float)
    n=1<<(max(512,8*K+1)-1).bit_length();ks=np.arange(n//2+1,dtype=float)
    res=[]
    for t in nodes:
        z=chebval(2*t-1,c);theta,v,w=n*np.fft.irfft(np.stack((z,1j*k*z,-k*k*z)),n=n)
        mix=w*w-.5*v**4;s=np.fft.rfft(mix)/n;s[0]=0;s[1:]/=1j*ks[1:]
        tmean=np.mean((-v*w+n*np.fft.irfft(s,n=n))*np.sin(theta))
        res.append([-mix.mean(),tmean])
    res=np.array(res);lr=init[0]+Q@(h*res[:,0]);F=np.c_[res[:,0],8*np.exp(lr)*res[:,1],8**4*np.exp(4*lr)]
    integ=h*F;end=init+Q[-1]@integ;grid=np.cos(np.pi*np.arange(p+1)/p)
    C=dct(legvander(grid,p)@J@integ,type=1,axis=0)/p;C[[0,-1]]*=.5
    values=complete(init,end,C[2:]).real
    return end,values
def run_full(src,out,startat,stop,fac,deg,div):
    m=json.loads((here/(src+'.json')).read_bytes());raw=np.load(here/(src+'.npz'));D=m['spatial_scale'];ts=np.asarray(m['knots'],dtype=float)/m['time_scale']
    basis=[max(192,32*ceil(fac*x/32)) for x in m['space_degree']];outdir=here/(out+'_slabs');outdir.mkdir(exist_ok=True)
    dest=here/(out+'.json')
    if dest.is_file():
        doc=json.loads(dest.read_text());rows=doc['rows'];n0=rows[-1]['i']+1
        z=np.load(outdir/('s%03d.npz'%(n0-1)));last=rows[-1]['count']-1
        zz=z['right'+str(last)];sc=z['scalar_right'+str(last)]
    else:
        assert startat==0
        R,I,divisor=initial_coefficients(json.loads(seedpath.read_bytes()))
        zz=np.array([complex(int(a)/divisor,int(b)/divisor) for a,b in zip(R,I)]);sc=np.zeros(3);rows=[];n0=0
    for i in range(n0,min(stop,m['slices'])):
        K=basis[i];zz=resize(zz,K);A=(raw['r'+str(i)]+1j*raw['i'+str(i)])/D;states={};ss=[];j=0
        def finish(begin,end,zleft,sleft,depth=0):
            nonlocal j
            try:
                C,right,record=nodal(A,ts[i:i+2],float(begin),float(end),zleft,K,deg)
                if record['endpoint_change']>1e-12:raise ArithmeticError('non-convergent Radau proposal')
            except ArithmeticError:
                if depth>=6:raise
                mid=(begin+end)/2;zm,sm=finish(begin,mid,zleft,sleft,depth+1)
                return finish(mid,end,zm,sm,depth+1)
            if end==1 and i+1<len(basis) and basis[i+1]<K:right[basis[i+1]+1:]=0
            tail=C[2:].copy();C=complete(zleft,right,tail)
            sr,scal=scalar(C,record['h'],sleft);qual=defect(C,record['h'])
            entry=dict(sub=j,begin=[begin.numerator,begin.denominator],end=[end.numerator,end.denominator],**record,**qual)
            states['left'+str(j)]=zleft;states['right'+str(j)]=right;states['tail'+str(j)]=tail
            states['scalar_left'+str(j)]=sleft;states['scalar_right'+str(j)]=sr;states['scalar_tail'+str(j)]=scal[2:]
            ss.append(entry);j+=1
            return right,sr
        for jj in range(div):zz,sc=finish(Fraction(jj,div),Fraction(jj+1,div),zz,sc)
        np.savez_compressed(outdir/('s%03d.npz'%i),**states)
        rows.append(dict(i=i,K=K,count=len(ss),sub=ss,**{k:sum(r[k] for r in ss) for k in ('W','L2','Hm2','low16','exterior')}))
        info=dict(source=src,spatial_factor=fac,degree=deg,default_sub=div,rows=rows,natural_time=ts[i+1],physical_estimate=sc[2],log_scale=sc[0],center_y=sc[1],complete=i+1==m['slices'],rigorous=False)
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(info,indent=2));tmp.replace(dest)
        print(i,K,len(ss),rows[-1]['L2'],rows[-1]['Hm2'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=227);p.add_argument('--factor',type=float,default=1.55);p.add_argument('--degree',type=int,default=12);p.add_argument('--sub',type=int,default=2)
    a=p.parse_args();run_full(a.src,a.out,a.start,a.stop,a.factor,a.degree,a.sub)

