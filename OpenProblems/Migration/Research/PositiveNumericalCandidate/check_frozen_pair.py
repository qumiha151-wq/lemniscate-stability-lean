"""Recheck exact input regularity and dyadic height enclosures without evolving the PDE."""
from hashlib import sha256
from fractions import Fraction as Q
from pathlib import Path
import json
import numpy as np
from initial_support_exact import bounds

def exact_regular(geo):
    m=geo['modes']
    real=np.zeros(4*m+1,dtype=object)
    imag=np.zeros(4*m+1,dtype=object)
    for a,b in geo['coef']:
        re=np.asarray(a,dtype=object);im=np.asarray(b,dtype=object)
        u=np.r_[re[::-1],0,re];v=np.r_[im[::-1],0,-im]
        real+=np.convolve(u,u)-np.convolve(v,v)
        imag+=2*np.convolve(u,v)
    D=(2*geo['den'])**2
    radius=2*sum(abs(real[2*m+1:])+abs(imag[2*m+1:]))
    return Q(int(real[2*m]-radius),D)

def q(x):
    return Q(x['num'],x['den'])

def verify(curve_path,data,diagnostic):
    assert sha256(curve_path.read_bytes()).hexdigest()==data['input_sha256']
    geo=json.loads(curve_path.read_bytes())
    regular=exact_regular(geo)
    assert regular==Q(diagnostic['regularity']['norm_squared_lower_numerator'],diagnostic['regularity']['denominator'])>0
    initial=bounds(geo,data['exact_input_height']['nodes'])
    assert initial==data['exact_input_height']
    term=data['frozen_terminal_profile']
    A,B=term['cosine'],term['sine'];m=len(A)
    ref=dict(scale=1,den=term['denominator'],modes=m,coef=[
        [[0]*m,[0]*m],
        [[k*b for k,b in enumerate(B,1)],[-k*a for k,a in enumerate(A,1)]]])
    later=bounds(ref,data['exact_frozen_terminal_height']['nodes'])
    offset=Q(term['constant'],term['denominator'])
    for key in ['maximum','minimum']:
        for a,b in zip(later[key],data['exact_frozen_terminal_height'][key]):
            assert q(a)+offset==q(b)
    gap=q(later['minimum'][0])+offset-q(initial['maximum'][1])
    assert gap==q(data['frozen_pair_gap_lower'])
    assert data['actual_trajectory_error_verified'] is False
    return regular,gap

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument('source')
    cli.add_argument('snapshot')
    a=cli.parse_args();p=Path(__file__).resolve().parent
    reg,gap=verify(p/(a.source+'.curve.json'),json.loads((p/(a.snapshot+'.json')).read_text()),
                   json.loads((p/(a.source+'.json')).read_text()))
    print('Normalized squared material speed lower bound',reg,float(reg))
    print('Exact input to frozen numerical height profile gap lower bound',gap,float(gap))

