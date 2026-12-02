"""Check a displacement enclosure in a local Cartesian parabolic gauge."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json

from velocity_data import geometric_data


def bounds(data, ell, radius):
    p,q,r,s,d,c,e,b=(data[k] for k in 'pqrsdceb')
    base=1/(1-d)
    forcing=base**2*s+6*c*base**3*r+(4*e*base**3+19*c*c*base**4+Q(3,2)*b*b*base**4)*q
    dp,dq,dr=ell**3*radius,ell**2*radius,ell*radius
    P,Q2,R=p+dp,q+dq,r+dr
    D=d+(2*p+dp)*dp
    if D>=1:
        return None
    I=1/(1-D)
    C=c+p*dq+dp*Q2
    B=b+p*dq+dp*Q2
    E=e+(2*q+dq)*dq+p*dr+dp*R
    ld=2*P*ell**3
    lc=Q2*ell**3+P*ell**2
    le=2*Q2*ell**2+R*ell**3+P*ell
    g=4*E*I**3+(19*C**2+Q(3,2)*B**2)*I**4
    lg=4*(le*I**3+3*E*I**4*ld)+(38*C+3*B)*lc*I**4+4*(19*C*C+Q(3,2)*B*B)*I**5*ld
    lip=(I**2-1)+2*I**3*ld*(s+radius)
    lip+=6*(C*I**3*ell+R*(lc*I**3+3*C*I**4*ld))
    lip+=g*ell**2+lg*Q2
    return dict(base_forcing=forcing,inverse_defect=D,lipschitz=lip,
                ball_ratio=forcing/radius+lip)


def upper(x, den=10**9):
    return Q(-(-x.numerator*den//x.denominator),den)


def run(source):
    exact,scale,sha=geometric_data(source)
    data={k:upper(v,10**6) for k,v in exact.items()}
    best=None
    # Rational fourth roots give rational h and rational embedding constants.
    for exponent in range(2,6):
        for m in range(10,101):
            ell=Q(m,10**(exponent+2))
            for cost in (2,3,4,6,8):
                radius=cost*10**9
                values=bounds(data,ell,radius)
                if values and values['ball_ratio']<1 and (best is None or ell>best[0]):
                    best=(ell,radius,values)
    assert best
    ell,radius,limits=best
    # With an outward-rounded first-step estimate, the displacement is at most
    # scale*h*forcing/(1-lip). Keeping the sharper rhs is legitimate by fixing
    # the unique point inside the enclosing ball of radius h*radius.
    h=ell**4
    displacement=scale*h*limits['base_forcing']/(1-limits['lipschitz'])
    return dict(input_sha256=sha,spatial_scale=scale,strip_weight="32769/32768",
                velocity_bounds={k:str(v) for k,v in data.items()},fourth_root_step=str(ell),
                normalized_time=str(h),physical_time=str(scale**4*h),enclosing_radius=radius,
                bounds={k:str(upper(v)) for k,v in limits.items()},
                physical_displacement_upper=str(upper(displacement,10**16)))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    report=run(args.input)
    formatted=json.dumps(report,indent=2)+'\n'
    if args.output:
        args.output.write_text(formatted,encoding='utf8')
    print(formatted,end='')
