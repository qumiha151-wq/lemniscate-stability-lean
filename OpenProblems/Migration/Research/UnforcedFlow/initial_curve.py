"""Exact angle coefficients and numerical samples of the migrating initial immersion."""
import argparse
from fractions import Fraction
from math import cos,pi,sin
from pathlib import Path

TABLE=Path(__file__).with_name('initial_angle_coefficients.txt')

def angle_coefficients():
    """Return the constant angle and the cosine and sine coefficients as Fractions."""
    D=70368744177664
    ac=[];bs=[]
    for line in TABLE.read_text(encoding='ascii').splitlines():
        if not line or line.startswith('#'):
            continue
        k,c,s=map(int,line.split())
        if k!=len(ac)+1:raise ValueError('Out-of-order Fourier table')
        ac.append(Fraction(c,D));bs.append(Fraction(s,D))
    if len(ac)!=500:raise ValueError('Incomplete Fourier table')
    bs[0]+=Fraction(113680087014457274194441,40564819207303340847894502572032)
    ac[23]+=Fraction(69782410448738776397108433,10384593717069655257060992658440192)
    return Fraction(110290786044583,D),ac,bs

def sample_curve(n):
    """Sample the upper-half-plane starting curve, with the physical scale and vertical shift."""
    if n<1001:raise ValueError('Use at least 1001 samples to resolve the input angle')
    constant,ac,bs=angle_coefficients()
    coeffs=[(k+1,float(c),float(s)) for k,(c,s) in enumerate(zip(ac,bs))]
    delta=2*pi/n;unit=[]
    for j in range(n):
        x=j*delta
        a=float(constant)+sum(c*cos(k*x)+s*sin(k*x) for k,c,s in coeffs)
        unit.append(complex(cos(a),sin(a)))
    mean=sum(unit)/n
    points=[0j]
    for j in range(1,n):
        points.append(points[-1]+delta*((unit[j-1]+unit[j])/2-mean))
    center=sum(points)/n
    for j,z in enumerate(points):
        y=8*(z-center)
        yield j*delta,-y.real,9/40-y.imag

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--samples',type=int,default=4096)
    args=p.parse_args()
    print('x\tX1\tX2')
    for row in sample_curve(args.samples):print('\t'.join(format(x,'.15g') for x in row))
