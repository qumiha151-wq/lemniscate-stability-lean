"""Audit a physical-time displacement enclosure for the frozen Fourier input."""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse,json
from velocity_data import geometric_data
from initial_disk import disk

def up_sqrt(q, den=10**12):
    value=q.numerator*den**2
    k=isqrt(value//q.denominator)
    return Q(k+(k*k*q.denominator<value),den)

def down_sqrt(q,den=10**12):
    return Q(isqrt(q.numerator*den**2//q.denominator),den)

def run(path):
    raw=path.read_bytes()
    g=json.loads(raw)
    coeff,sc,den=g['coef'],g['scale'],g['den']
    info,_,label=geometric_data(path)
    assert sha256(raw).hexdigest()==label
    d=1-info['d']
    assert 0<d<=1
    energy=Q(355,113)*sum(Q((i*a)**2,den**2) for coord in coeff for row in coord for i,a in enumerate(row,1))/(2*sc*d*d)
    E=Q(-(-energy.numerator*100//energy.denominator),100)
    # At any regular time L >= 2*pi^2/E. The variance gives
    # W >= 2*sqrt(variance) for the mean-zero initial vertical height.
    width_sq=sum(Q(2*(sc*a)**2,(den*i)**2) for row in coeff[1] for i,a in enumerate(row,1))
    width=down_sqrt(width_sq)
    initial_length=6*sc*d
    polygon=disk(path)
    h,r=Q(14,10**8),Q(14,1000)
    minimum_length=initial_length-up_sqrt(2*E**2*h)
    assert 2*r<minimum_length
    z=2*up_sqrt(E*r**3/20)+up_sqrt(h*E/(2*r))+up_sqrt(E**2*h/2)
    shared=Q(polygon['initial_disk_radius'])-z
    assert shared>Q(7,1000)
    return dict(input_sha256=label,energy_upper=str(E),normalized_speed_squared_lower=str(d),
                initial_length_lower=str(initial_length),initial_vertical_width_lower=str(width),
                physical_horizon=str(h),arclength_half_width=str(r),material_displacement_upper=str(z),
                initial_polygon=polygon,common_convex_hull_disk_radius_lower=str(shared),
                scope='Analytic uniform material displacement and a common disk in every convex hull throughout the initial physical interval. No later slice is enclosed.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path);p.add_argument('--output',type=Path)
    a=p.parse_args()
    o=run(a.input);s=json.dumps(o,indent=2)+'\n'
    print(s,end='')
    if a.output:a.output.write_bytes(s.encode())

