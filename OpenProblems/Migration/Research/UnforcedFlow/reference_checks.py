"""Independent exact initial data and terminal curvature checks for the restarted family."""
from pathlib import Path
from fractions import Fraction as F
import hashlib
import json
import argparse
import numpy as np

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--inputs', type=Path, required=True)
parser.add_argument('--out', type=Path, default=Path('reference_checks.json'))
opt=parser.parse_args()
src=opt.inputs
from flint import arb,acb,ctx
ctx.prec=128

def q(v):
    return F(*float(v).as_integer_ratio())
def exact(v):
    return arb(v.numerator)/v.denominator
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name):
    return json.loads((src/(name+'.json')).read_bytes())
sp=src/'closure500.angle.json'
seed=json.loads(sp.read_bytes())
cos=[F(v,seed['denominator']) for v in seed['cosine']]
sin=[F(v,seed['denominator']) for v in seed['sine']]
closure=seed['closure']
for (kind,k),a in zip(seed['correction_basis'],closure['center_numerators']):
    (cos if kind=='cos' else sin)[k-1]+=F(a,closure['center_denominator'])
high0=src/'radau_tight_slabs/s000.npz'
low0=src/'correct_early_slabs/s000.npz'
high=np.load(high0)['left0']
low=np.load(low0)['left0']
e=F(0); changed=[]
for k in range(max(len(high),len(low),len(cos)+1,len(sin)+1)):
    z=high[k] if k<len(high) else 0j
    t=low[k] if k<len(low) else 0j
    a=F(seed['constant'],seed['denominator']) if k==0 else (cos[k-1]/2 if k<=len(cos) else F(0))
    b=-sin[k-1]/2 if 1<=k<=len(sin) else F(0)
    d=abs(a-q(z.real)-q(t.real))+abs(b-q(z.imag)-q(t.imag))
    if d:changed.append(k)
    e+=(1 if k==0 else 2)*d
eta=e+F(2,closure['exact_root_box_radius_denominator'])
assert 8*eta<F(2460644,10**38)<F(1,10**30)

terminal=src/'radau_tight_slabs/s226.npz'
coeff=np.load(terminal)['right1']
assert len(coeff)==193
a=[acb(-exact(q(z.imag)),exact(q(z.real)))*k for k,z in enumerate(coeff)]
der=2*sum(k*k*(abs(q(z.real))+abs(q(z.imag))) for k,z in enumerate(coeff))
n=4096
largest=arb(0)
for l in range(n):
    sn,cs=(arb(2*l)/n).sin_cos_pi()
    t=acb(cs,sn);v=acb(0)
    for c in reversed(a):v=v*t+c
    upper=abs(2*v.real).upper()
    if upper>largest:largest=upper
grid=largest+arb.pi()/n*exact(der)
assert grid<exact(F(64,10))
old=read('physical_tube')['rows'][-1]
cap=read('curvature_caps')['rows'][-1]
rho=read('transport_complete')['rows'][-1]['exact_new_rho_lower']
assert q(old['metric_error_normalized'][0])<F(1,10**7)
assert q(cap['curvature_box'][0])==F(1,4096)
assert q(cap['root'])<5
assert q(rho)>F(919,100)
# True/closed-reference log-radius error <= .001, corrected/old ideal <= 1e-6,
# and |g|<=1e-9. The projected reference radius is >= rho_ideal*(1-|g|).
lower=exact(q(rho))*(-exact(F(1001,10**6))).exp()*(1-exact(F(1,10**9)))
assert lower>exact(F(917,100))
curv=(grid+exact(q(cap['root']))*(exact(q(old['metric_error_normalized'][0]))+
      exact(q(cap['curvature_box'][0]))))/lower
assert curv<exact(F(7,10))
result=dict(seed_sha256=sha(sp),initial_high_sha256=sha(high0),initial_low_sha256=sha(low0),
    nonzero_initial_modes=changed,initial_eta=[eta.numerator,eta.denominator],
    terminal_high_sha256=sha(terminal),terminal_grid=n,terminal_grid_node_upper=str(largest),
    terminal_spatial_derivative_upper=str(exact(der)),terminal_whole_circle_v_upper=str(grid),
    conditional_radius_lower=str(lower),conditional_terminal_physical_curvature_upper=str(curv))
opt.out.write_text(json.dumps(result,indent=2)+'\n')
print('8*eta < 2.460644e-32; terminal curvature < 0.7 under the specified tubes;',grid,curv)
