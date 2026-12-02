"""Verify the constant-speed initial curve and all three frozen geometric separations."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json
from certified_angle_input import certify
from angle_initial_support import enclose
from initial_support_exact import bounds
from regularity_interval import speed_bounds
here=Path(__file__).resolve().parent
def read(name):
    return json.loads((here/name).read_bytes())
def frac(row):
    return Q(row['num'],row['den'])
def frozen_min(term,N):
    A,B,D=term['cosine'],term['sine'],term['denominator'];m=len(A)
    derivative=dict(scale=1,den=D,modes=m,coef=[[[0]*m,[0]*m],
       [[k*b for k,b in enumerate(B,1)],[-k*c for k,c in enumerate(A,1)]]])
    support=bounds(derivative,N)
    return [frac(q)+Q(term['constant'],D) for q in support['minimum']]
def check_angle():
    h=sha256((here/'closure500.angle.json').read_bytes()).hexdigest()
    seed=read('closure500.angle.json');old=seed['closure']
    out=certify(seed,old['grid'],at_center=old['center_numerators'])
    for key in ('center_numerators','center_denominator','fourier_X_error_upper_fraction','exact_root_box_radius_denominator'):
        assert out[key]==old[key]
    assert out['contraction_verified']
    assert out['residual_upper_units_1e125']<=old['residual_upper_units_1e125']
    assert out['jacobian_inverse_infinity_norm_upper_millionths']<=old['jacobian_inverse_infinity_norm_upper_millionths']
    support=read('closure500_support.json');re=enclose(seed,support['grid']);assert support['input_sha256']==h
    for k in ['true_initial_maximum','true_initial_minimum']:assert re[k]==support[k]
    end=read('closure500_endpoint.json');assert end['angle_sha256']==h
    mn=frozen_min(end['terminal_dyadic_profile'],end['integer_grid_nodes'])
    assert mn==[frac(q) for q in end['terminal_height_minimum']]
    _,u,D=support['true_initial_maximum']
    gap=mn[0]-Q(u,D)
    assert gap==frac(end['certified_initial_to_frozen_gap_lower']) and gap>0
    assert not end['true_pde_to_terminal_reference_verified']
    print('Exactly closed constant-speed angle; exact initial-to-frozen gap',float(gap),flush=True)
def check_material(name,tag):
    g=read(name+'.curve.json');h=sha256((here/(name+'.curve.json')).read_bytes()).hexdigest()
    stored=read(tag+'_regularity.json');assert stored['input_sha256']==h
    proof=speed_bounds(g,stored['mesh']);assert proof['normalized_material_squared_speed']==stored['normalized_material_squared_speed']
    reg=frac(stored['normalized_material_squared_speed']['minimum'][0]);assert reg>0
    end=read(tag+'_snapshot.json');assert end['input_sha256']==h
    initial=bounds(g,end['exact_input_height']['nodes']);assert initial==end['exact_input_height']
    later=end['exact_frozen_terminal_height'];mn=frozen_min(end['frozen_terminal_profile'],later['nodes'])
    assert mn==[frac(q) for q in later['minimum']]
    gap=mn[0]-frac(initial['maximum'][1]);assert gap==frac(end['frozen_pair_gap_lower']) and gap>0
    assert not end['actual_trajectory_error_verified']
    print(name,'squared speed at least',float(reg),'and exact initial-to-frozen gap',float(gap),flush=True)
if __name__=='__main__':
    check_angle()
    check_material('fitted_border_116','fit116')
    check_material('fitted_low_160','fit160')

