"""Audit the terminal section from exact Fourier data and the recorded comparison bounds."""
from pathlib import Path
import json
from flint import arb, acb, ctx

def check():
    ctx.prec=128
    data=json.loads(Path(__file__).with_name('terminal_section.json').read_bytes())
    def ball(pair):
        return arb(pair[0])/pair[1]
    bounds={name:ball(pair) for name,pair in data['inputs'].items()}
    z=[acb(ball(a),ball(b)) for a,b in data['fourier']]
    der=[acb(0,k)*c for k,c in enumerate(z)]
    n=4096
    m=arb(0)
    for j in range(n):
        root=acb((arb(2*j)/n).cos_pi(),(arb(2*j)/n).sin_pi())
        value=acb(0)
        for coeff in reversed(der):
            value=value*root+coeff
        m=max(m,2*abs(value.real).upper())
    second=sum((2*k*k*(abs(c.real)+abs(c.imag)) for k,c in enumerate(z)),arb(0))
    theta_derivative=m+arb.pi()*second/n
    curvature=theta_derivative/(bounds['exact_new_rho_lower']*(1-bounds['terminal_reference_closure'])**2)
    distance_to_center=max(abs(bounds['old_min_lower']-bounds['old_center_polynomial']).upper(),
        abs(bounds['old_min_upper']-bounds['old_center_polynomial']).upper())+bounds['old_center_error']
    scale_cost=bounds['log_scale_difference'].expm1()*distance_to_center
    angular_cost=2*bounds['exact_new_rho_upper']*bounds['angular_L2_difference']
    # The stored Chebyshev center derivative uses the polynomial log radius.
    # Its continuously integrated radius can be larger by this factor.
    # Every summand in the archived center comparison bound is nonnegative.
    old_log_error=arb(4402)/10**12
    center_cost=old_log_error.exp()*bounds['center_diff']
    height_gap=(bounds['old_min_lower']-bounds['initial_max_upper']-center_cost-scale_cost-angular_cost)
    assert curvature<arb(7)/10
    assert height_gap>arb(108)/10000
    assert height_gap>arb(1083673)/10**8
    subtotal=arb(1695)/10**6*(2*arb.pi()).sqrt()
    assert subtotal < arb(425)/100000
    g=arb(108)/10000
    K=arb(71)/100
    r=arb(17)/100
    cost=2*(g**2*r-g*K*r**3/3+K**2*r**5/20)/(1+K*g/2)**2
    assert K*r*r/2 < g and cost.sqrt() > arb(455)/100000
    print('Terminal derivative, curvature, gap lower bound, source ceiling, contact threshold')
    print(theta_derivative,curvature,height_gap,subtotal,cost.sqrt())

if __name__=='__main__':
    check()
