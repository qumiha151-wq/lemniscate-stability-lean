"""Rigorous separation of an exactly closed initial curve and its frozen numerical height reference."""
from explicit_angle_replay import cart,cart_start,np,here,argparse,json,sha256
from snapshot_enclosure import freeze_height,exact_fraction,fraction_row
from initial_support_exact import bounds
from fractions import Fraction as Q
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('angle');p.add_argument('support');p.add_argument('out')
    p.add_argument('--n',type=int,default=6144);p.add_argument('--step',type=float,default=.03);p.add_argument('--nodes',type=int,default=32768)
    a=p.parse_args();f=here/(a.angle+'.angle.json');seed=json.loads(f.read_bytes())
    up=json.loads((here/(a.support+'.json')).read_bytes());digest=sha256(f.read_bytes()).hexdigest();assert up['input_sha256']==digest
    captured=[None]
    def collect(t,physical,z):captured[0]=z
    forward=cart(None,seed['pseudotime'],a.n,a.step,observe=collect,initial_state=cart_start(seed,a.n))
    term=freeze_height(captured[0].imag);A,B,D=term['cosine'],term['sine'],term['denominator'];m=len(A)
    derivative=dict(scale=1,den=D,modes=m,coef=[[[0]*m,[0]*m],
       [[k*b for k,b in enumerate(B,1)],[-k*c for k,c in enumerate(A,1)]]])
    check=bounds(derivative,a.nodes);offset=Q(term['constant'],D)
    terminal_min=[exact_fraction(u)+offset for u in check['minimum']]
    _,u,den=up['true_initial_maximum'];gap=terminal_min[0]-Q(u,den)
    result=dict(angle_sha256=digest,numerical_forward=forward,terminal_dyadic_profile=term,
                terminal_height_minimum=[fraction_row(u) for u in terminal_min],integer_grid_nodes=a.nodes,
                true_initial_upper=fraction_row(Q(u,den)),certified_initial_to_frozen_gap_lower=fraction_row(gap),
                true_pde_to_terminal_reference_verified=False)
    (here/(a.out+'.json')).write_text(json.dumps(result,indent=2));print(float(gap),terminal_min[0],flush=True)

