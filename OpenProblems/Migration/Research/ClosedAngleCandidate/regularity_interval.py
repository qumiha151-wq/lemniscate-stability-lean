"""Bound the full squared material speed of any exact trigonometric immersion candidate."""
import argparse,json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import numpy as np
from initial_support_exact import bounds,here

def speed_bounds(g,N):
    m=g['modes'];D=(2*g['den'])**2
    re=np.zeros(4*m+1,dtype=object);im=np.zeros(4*m+1,dtype=object)
    for A,B in g['coef']:
        a=np.asarray(A,dtype=object);b=np.asarray(B,dtype=object)
        u=np.r_[a[::-1],0,a];v=np.r_[b[::-1],0,-b]
        re+=np.convolve(u,u)-np.convolve(v,v);im+=2*np.convolve(u,v)
    const=Q(int(re[2*m]),D)
    der_a=[-2*i*int(q) for i,q in enumerate(im[2*m+1:],1)]
    der_b=[-2*i*int(q) for i,q in enumerate(re[2*m+1:],1)]
    curve=dict(scale=1,den=D,modes=2*m,coef=[[[0]*(2*m),[0]*(2*m)],[der_a,der_b]])
    values=bounds(curve,N)
    out={}
    for key in ('minimum','maximum'):
        out[key]=[]
        for row in values[key]:
            v=const+Q(row['num'],row['den'])
            out[key].append(dict(num=v.numerator,den=v.denominator,approx=float(v)))
    return dict(normalized_material_squared_speed=out,mesh=N,global_second_derivative_bound=values['absolute_second_derivative_upper'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');p.add_argument('--nodes',type=int,default=8192)
    a=p.parse_args();f=here/(a.source+'.curve.json');out=speed_bounds(json.loads(f.read_bytes()),a.nodes)
    out['input_sha256']=sha256(f.read_bytes()).hexdigest();(here/(a.out+'.json')).write_text(json.dumps(out,indent=2))
    print([z['approx'] for z in out['normalized_material_squared_speed']['minimum']],flush=True)

