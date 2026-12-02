"""Enclose the vertical velocity at all initial supporting points of a Fourier immersion."""
import argparse
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import sys

try:
    from flint import acb, arb, ctx
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'pydeps'))
    from flint import acb, arb, ctx


def real(value):
    return arb(value.numerator)/value.denominator


def bound(z, places=8):
    den=10**places
    return [int((z.lower()*den).floor().unique_fmpz()),int((z.upper()*den).ceil().unique_fmpz()),den]


def smooth_support(path, nodes=65536):
    ctx.prec=120
    g=json.loads(path.read_bytes())
    sc,den,m=g['scale'],g['den'],g['modes']
    assert nodes>2*m and nodes%2==0
    # Complex one-sided coefficients: Re sum_k z[k] exp(ikx).
    velocity=[[acb(arb(a)*sc/den,-arb(b)*sc/den) for a,b in zip(aa,bb)] for aa,bb in g['coef']]
    primitive=[z/(acb(0,j)) for j,z in enumerate(velocity[1],1)]
    vector=[acb(0) for _ in range(nodes)]
    for j,z in enumerate(primitive,1):
        vector[j]=z*nodes
    heights=[z.real for z in acb.dft(vector,inverse=True)]
    # The interval is centred on the nearest mesh point of a true extremum.
    rad=arb.pi()/nodes
    max_second=sum(abs(z)*j for j,z in enumerate(velocity[1],1))
    mesh_loss=max_second*rad**2/2
    top=max(z.lower() for z in heights)
    bottom=min(z.upper() for z in heights)
    half=Fraction(1,2*nodes)
    depth=5
    polynomials=[]
    fourth=3  # Derivative order of velocity needed for X''''.
    remainders=[]
    for component in velocity:
        derivatives=[component]
        for _ in range(fourth+depth):
            derivatives.append([v*acb(0,j) for j,v in enumerate(derivatives[-1],1)])
        polynomials.append(derivatives)
        remainders.append([sum(abs(z) for z in deriv) for deriv in derivatives])

    def cell(center, width):
        sn,cs=(2*real(center)).sin_cos_pi()
        step=acb(cs,sn)
        powers=[step**j for j in range(1,m+1)]
        delx=2*arb.pi()*real(width)
        diff=arb(0,delx.abs_upper())
        result=[]
        for row,sums in zip(polynomials,remainders):
            values=[]
            for deriv in row[:fourth+depth]:
                z=sum(a*b for a,b in zip(deriv,powers))
                values.append(z.real)
            enclosed=[]
            for i in range(fourth+1):
                error=sums[i+depth]*delx**depth/factorial(depth)
                v=values[i+depth-1]/factorial(depth-1)
                for j in range(depth-2,-1,-1):
                    v=v*diff+values[i+j]/factorial(j)
                enclosed.append(v+arb(0,error.abs_upper()))
            result.append(enclosed)
        return result

    report={}
    for name,sign,height in [('maximum',1,top),('minimum',-1,bottom)]:
        indices=[i for i,z in enumerate(heights) if not sign*(height-z)>mesh_loss]
        tally=0
        items=[]
        for i in indices:
            cx=Fraction(i,nodes)
            (px,qx,rx,sx),(py,qy,ry,sy)=cell(cx,half)
            if not py.contains(0):
                continue
            assert not px.contains(0)
            # At a vertical support point py=0. The normal is vertical and
            # every tangential parametrization gives the same vertical speed.
            normal=(-2*px**2*sy+12*px*qx*ry+(8*px*rx-30*qx**2+5*qy**2)*qy)/(2*px**6)
            items.append(dict(node=i,vertical_velocity=bound(normal,4),height_second=bound(qy,4)))
            tally+=1
        assert tally
        report[name]=dict(height=bound(height.union(height+sign*mesh_loss)),coarse_cells=len(indices),critical_cells=items)
    return dict(curve_sha256=sha256(path.read_bytes()).hexdigest(),nodes=nodes,period='2*pi',support=report)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('curve',type=Path)
    cli.add_argument('--output',type=Path)
    args=cli.parse_args()
    obj=smooth_support(args.curve)
    result=json.dumps(obj,indent=2)+'\n'
    if args.output:
        args.output.write_bytes(result.encode())
    print(result,end='')
