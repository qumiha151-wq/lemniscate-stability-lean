"""Outward verification of a normal-Jacobi upper bound for rational Fourier data.

The supplied dyadic matrix function is arbitrary proof data. The independent
validator reads it verbatim and checks positivity of two-by-two real matrices.
"""
from pathlib import Path
from fractions import Fraction
import argparse
import base64
import hashlib
import json
from math import factorial
import struct
import sys
import zlib
here=Path(__file__).resolve().parent
try:
    from flint import acb,arb,ctx
except ImportError:
    sys.path.insert(0,str(here.parents[1]/'pydeps'))
    from flint import acb,arb,ctx


def derivatives(geo,n):
    scale,den=geo['scale'],geo['den']
    x,y=geo['coef']
    base=arb(scale)/(2*den)
    coef=[acb(0) for _ in range(n)]
    for j,(cx,sx,cy,sy) in enumerate(zip(x[0],x[1],y[0],y[1]),1):
        coef[j]=acb(cx+sy,cy-sx)*base
        coef[-j]=acb(cx-sy,cy+sx)*base
    assert 2*geo['modes'] < n
    v=[]
    for order in range(5):
        v.append(acb.dft([n*z for z in coef],inverse=True))
        for j in range(1,geo['modes']+1):
            coef[j]*=acb(0,j)
            coef[-j]*=acb(0,-j)
    bound=sum(abs(c) for c in coef)
    return v,bound


def run(input_path,certificate,output=None):
    ctx.prec=100
    geo=json.loads(input_path.read_bytes())
    if certificate.suffix==".json":
        proof=json.loads(certificate.read_bytes())
        assert proof["format"]=="periodic-symmetric-triples-third-differences-v1"
        count,scale,denominator=(proof[k] for k in ("nodes","scale","denominator"))
        packed=zlib.decompress(base64.b64decode(proof["data"],validate=True))
        assert len(packed)==12*count
        channels=[]
        for j in range(3):
            channel=[v[0] for v in struct.iter_unpack("<i",packed[4*count*j:4*count*(j+1)])]
            for order in range(3):
                total=0
                for i,v in enumerate(channel):
                    total+=v
                    channel[i]=total
            channels.append(channel)
        raw=(struct.pack("<IIQ",count,scale,denominator)
             +b"".join(struct.pack("<qqq",*triple) for triple in zip(*channels)))
    else:
        raw=zlib.decompress(certificate.read_bytes())
    n,m,den=struct.unpack('<IIQ',raw[:16])
    assert len(raw)==16+24*n and n>2*geo['modes'] and m>0 and den>0
    mat=list(struct.iter_unpack('<qqq',raw[16:]))
    jets,bound=derivatives(geo,n)
    diam=2*arb.pi()/n
    raw_peak_lower=0
    checked=0
    refinements=0
    worst_level=0
    for j in range(n):
        zero=[row[j] for row in jets]
        left=[arb(v)/den for v in mat[j]]
        delta=[arb(y-x)/den for x,y in zip(mat[j],mat[(j+1)%n])]
        def fields(off):
            du=diam*off
            z=[]
            for i in range(3):
                val=zero[4]/factorial(4-i)
                for u in range(3,i-1,-1):
                    val=val*du+zero[u]/factorial(u-i)
                err=arb(0,(bound*abs(du)**(5-i)/factorial(5-i)).abs_upper())
                z.append(val+acb(err,err))
            p,q,r=z
            g=abs(p)
            ratio=q/p
            k=ratio.imag/g
            ks=(((r/p)-ratio**2).imag/g-k*ratio.real)/g
            cur=(k/m)**2
            v=arb(29)/16*cur**2+(ks/m**2)**2/2
            return g,cur,v
        def box(index,level):
            nonlocal checked,refinements,worst_level,raw_peak_lower
            w=arb(1)/2**(level+1)
            off=arb((2*index+1)*w,w)
            g,cur,v=fields(off)
            x,y,z=[a+b*off for a,b in zip(left,delta)]
            step=m*g*diam
            a=1-v+delta[0]/step-arb(7)/2*cur*y-y*y
            b=delta[1]/step+x-arb(7)/4*cur*z-y*z
            c=cur+delta[2]/step+2*y-z*z
            if a>0 and a*c-b*b>0:
                checked+=1
                worst_level=max(level,worst_level)
                # A lower bound on this complete cell is a lower bound for
                # the maximum of the pointwise potential on the entire circle.
                if v*m**4 > raw_peak_lower+1000:
                    raw_peak_lower=max(raw_peak_lower,int(float((v*m**4).lower()))-2)
                    assert v*m**4 > raw_peak_lower
                return
            assert level<10,(j,index,level,str(a),str(b),str(c))
            refinements+=1
            box(2*index,level+1)
            box(2*index+1,level+1)
        box(0,0)
    result=dict(scope="One exact initial geometric slice. Outward real/complex ball computation. No positive-time PDE enclosure.",
                candidate_sha256=hashlib.sha256(input_path.read_bytes()).hexdigest(),
                certificate_sha256=hashlib.sha256(certificate.read_bytes()).hexdigest(),
                raw_certificate_sha256=hashlib.sha256(raw).hexdigest(),n=n,scale=m,dyadic_den=den,
                initial_logarithmic_normal_L2_rate_upper=m**4,old_square_potential_max_lower=raw_peak_lower,
                positive_cells=checked,subdivisions=refinements,max_subdivision_level=worst_level,
                precision=ctx.prec)
    out=output if output is not None else certificate.with_suffix('.verified.json')
    out.write_text(json.dumps(result,indent=2),'utf8')
    print(json.dumps(result),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('candidate',type=Path)
    p.add_argument('certificate',type=Path)
    args=p.parse_args()
    run(args.candidate,args.certificate)
