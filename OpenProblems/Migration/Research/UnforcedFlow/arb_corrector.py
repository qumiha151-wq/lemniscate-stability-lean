"""Independent Arb enclosure for exact dyadic high/low Radau correction polynomials."""
from certify_radau import integers,slab,ctx,here,json,np,Q
import argparse
from hashlib import sha256

def raw(hi,lo,idx,j):
    arrays=[];source=[]
    for nm in (hi,lo):
        p=here/(nm+'_slabs')/('s%03d.npz'%idx)
        source.append(sha256(p.read_bytes()).hexdigest())
        with np.load(p) as f:
            arrays.append(integers(*[f[k+str(j)] for k in ('left','right','tail')]))
    M=max(c[0].shape[0] for c in arrays);K=max(c[0].shape[1] for c in arrays);D=max(x[2] for x in arrays)
    re=np.zeros((M,K),dtype=object);im=re.copy()
    for x,y,d in arrays:
        a,b=x.shape;assert D%d==0
        re[:a,:b]+=x*(D//d);im[:a,:b]+=y*(D//d)
    return re,im,D,source

def run(low,i,j,bits):
    ctx.prec=bits;out=10**35
    re,im,D,source=raw('radau_tight',low,i,j)
    base=json.loads((here/'cheb_adapt.json').read_bytes())
    tag=json.loads((here/'radau_tight.json').read_bytes())['rows'][i]['sub'][j]
    h=Q(base['knots'][i+1]-base['knots'][i],base['time_scale'])*(Q(*tag['end'])-Q(*tag['begin']))
    values=slab(re,im,D,h,out)
    res=dict(high='radau_tight',low=low,i=i,j=j,input_sha256=source,bits=bits,denominator=out,bounds=values)
    (here/(low+'_arb_%d_%d.json'%(i,j))).write_text(json.dumps(res,indent=2))
    print({k:v/out for k,v in values.items()},flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('low');p.add_argument('i',type=int);p.add_argument('j',type=int);p.add_argument('--bits',type=int,default=152)
    a=p.parse_args();run(a.low,a.i,a.j,a.bits)
