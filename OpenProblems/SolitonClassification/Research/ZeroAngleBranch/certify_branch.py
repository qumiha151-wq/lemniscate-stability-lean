"""Outward-rounded uniform shooting and half-arc transversality at zero turn."""
from pathlib import Path
import hashlib,json,sys,argparse
here=Path(__file__).resolve().parent
for sibling in ('TwoInflectionProfiles','two_inflection_profiles'):
    path=here.parent/sibling
    if (path/'certify.py').is_file():
        sys.path.insert(0,str(path));break
else:raise RuntimeError('The sibling TwoInflectionProfiles/certify.py is required.')
import certify
from certify import arb,arb_mat,ctx,evolve,field,exactbounds

center=['1.6548754598234365','1.8128252384140608','4.3391787008426892']
inverse=[[384961,-1678,282987],[33941,259517,-261526],[-559993,-870687,0]]
def proof(exponent,delta_factor=1,steps=384,order=18):
    ctx.prec=224
    r=arb(1)/2**exponent;eps=delta_factor*r
    f0,_,_,_=evolve(center,arb(0),steps,order,True)
    z,signs,tubes,nodes=evolve(center,r,steps,order,True)
    fi=(1,3,4)
    velocity=field(z[:5]);J=arb_mat([[z[i+5],z[i+10],velocity[i]] for i in fi])
    B=arb_mat([[arb(n)/10**6 for n in row] for row in inverse])
    det=J.det()
    assert abs(B.det())>0 and det<0
    fcenter=field(f0[:5])
    J0=arb_mat([[f0[i+5],f0[i+10],fcenter[i]] for i in fi])
    from flint import acb
    d=(arb(15)/2).root(4);elliptic=acb(-1).elliptic_k()
    assert elliptic.imag.is_zero()
    bernoulli=[d,3/d,2*d*elliptic.real]
    assert all(abs(x-arb(c))<r for x,c in zip(bernoulli,center))
    defect=arb_mat([[int(i==j) for j in range(3)] for i in range(3)])-B*J
    rows=[sum(abs(defect[i,j]).upper() for j in range(3)).upper() for i in range(3)]
    lip=max(rows)
    base=arb_mat([[f0[i]] for i in fi])
    shifts=[(abs((B*base)[i,0])+abs(B[i,2])*eps).upper() for i in range(3)]
    shift=max(shifts)
    print('r=2^-',exponent,'eps/r',delta_factor,'J det',det.str(10),'lip',float(lip),'shift/r',float(shift/r),flush=True)
    assert lip+shift/r<1
    left=next(i for i,s in enumerate(signs) if s[0]=='0');right=max(i for i,s in enumerate(signs) if s[0]=='0')
    assert 0<left<=right<steps-1
    assert all(s[0]=='+' for s in signs[:left]) and all(s[0]=='-' for s in signs[right+1:])
    assert all(s[1]=='-' for s in signs[left:right+1])
    state_caps=[max(abs(t[j]).upper() for t in tubes) for j in range(5)]
    assert state_caps[0]<3 and state_caps[1]/8<3 and state_caps[2]<3 and state_caps[3]<3
    Jbounds=[[exactbounds(J[i,j]) for j in range(3)] for i in range(3)]
    print('uniquely isolated simple crossing steps',left,right,'caps',list(map(float,state_caps)),flush=True)
    print('J',[[J[i,j].str(9) for j in range(3)] for i in range(3)],flush=True)
    data={'center':center,'radius_power':-exponent,'angle_multiplier':delta_factor,'precision_bits':ctx.prec,'steps':steps,'order':order,
          'integrator_sha256':hashlib.sha256(Path(certify.__file__).read_bytes()).hexdigest(),
          'inverse_numerators':inverse,'inverse_denominator':10**6,'jacobian':Jbounds,'jacobian_det':exactbounds(det),
          'center_jacobian':[[exactbounds(J0[i,j]) for j in range(3)] for i in range(3)],'center_jacobian_det':exactbounds(J0.det()),
          'exact_bernoulli_parameters':[exactbounds(x) for x in bernoulli],
          'center_residual':[exactbounds(f0[i]) for i in fi],'row_defects':[exactbounds(v) for v in rows],
          'uniform_center_shifts_over_radius':[exactbounds(v/r) for v in shifts],
          'uniform_contraction':exactbounds(lip),'uniform_margin_over_radius':exactbounds(1-lip-shift/r),
          'half_arc_zero_steps':[left,right],'max_abs_k_v_p_q_theta':[exactbounds(z) for z in state_caps],
          'negative_derivative_on_zero_block':exactbounds(max(tubes[i][1].upper() for i in range(left,right+1)))}
    return data
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rad',type=int,default=16);p.add_argument('--angle',type=int,default=1)
    args=p.parse_args()
    data=proof(args.rad,args.angle)
    (here/f'zero_branch_{args.rad}_{args.angle}.json').write_text(json.dumps(data,indent=2)+'\n','utf8')
