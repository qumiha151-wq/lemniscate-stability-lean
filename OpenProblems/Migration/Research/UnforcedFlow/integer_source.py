"""Independently reconstruct the geometric source from exact integer convolution and Arb Gauss nodes."""
from arb_corrector import raw,here,json,np,Q,ctx
from integer_corrector import one,up
from corrected_input_checks import verify
from math import sqrt
from hashlib import sha256
import argparse

def replay(tag,i,j,bits):
    ctx.prec=bits+80
    re,im,L,hashes=raw('radau_tight',tag,i,j)
    p=len(re)-1;K=re.shape[1]-1;coeff=abs(re)+abs(im)
    cap=[int(x) for x in coeff.sum(axis=0)]
    def win(power):
        return up(sum((1 if k==0 else 2)*a*k**power for k,a in enumerate(cap))/L)
    def ltwo(power):
        return up(sqrt(sum((1 if k==0 else 2)*(a*k**power)**2 for k,a in enumerate(cap))/L**2))
    V=win(1);v2=ltwo(1);w2=ltwo(2);nxx=up(w2+V*v2)
    base=json.loads((here/'cheb_adapt.json').read_bytes())
    sub=json.loads((here/'radau_tight.json').read_bytes())['rows'][i]['sub'][j]
    h=Q(base['knots'][i+1]-base['knots'][i],base['time_scale'])*(Q(*sub['end'])-Q(*sub['begin']))
    bounds=one(re,im,L,h,bits)
    direct=mean=0.
    for band in bounds['bands']:
        k=band['low'];r=band['rms']
        direct+=r*(min(1,up(1/k+(V+2*nxx)/k**2)) if k else 1)
        mean+=r*(min(1,up(nxx/k**2)) if k else 1)
    return dict(p=p,K=K,angular_rms=bounds['L2'],direct_normal=up(direct),mean_tangent=up(mean),
            bands=bounds['bands'],roundoff=bounds['fixed_point_error'],V=V,V_L2=v2,W_L2=w2),hashes

def run(tag,out,start,stop,bits):
    dest=here/(out+'.json')
    rows=json.loads(dest.read_bytes())['rows'] if dest.exists() else []
    for i in range(start+len(rows),stop):
        subs=[];src=[]
        for j in range(2):
            rec,src=replay(tag,i,j,bits);subs.append(rec)
            print(i,j,rec['angular_rms'],rec['direct_normal'],rec['mean_tangent'],flush=True)
        rows.append(dict(i=i,high_sha256=src[0],low_sha256=src[1],sub=subs))
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(dict(start=start,bits=bits,rows=rows),indent=2));tmp.replace(dest)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('tag');a.add_argument('out')
    a.add_argument('--start',type=int,default=0);a.add_argument('--stop',type=int,default=227)
    a.add_argument('--bits',type=int,default=168)
    args=a.parse_args();run(args.tag,args.out,args.start,args.stop,args.bits)
