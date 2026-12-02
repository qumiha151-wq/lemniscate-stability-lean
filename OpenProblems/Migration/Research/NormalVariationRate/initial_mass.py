"""Verify actual finite-time projection overlaps for a specified closed initial curve."""
from pathlib import Path
import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial
from verify_rate import arb,acb,ctx,derivatives,here


def scalar(value):
    q=Fraction(value)
    return arb(q.numerator)/q.denominator


def verify(path,n=32768,output=None):
    ctx.prec=100
    geo=json.loads(path.read_bytes())
    jets,tail=derivatives(geo,n)
    scale,den=geo['scale'],geo['den']
    cy,sy=geo['coef'][1]
    coeff=[acb(0) for _ in range(n)]
    for j,(co,si) in enumerate(zip(cy,sy),1):
        coeff[j]=acb(co,-si)*n*scale/(2*den*acb(0,j))
        coeff[-j]=coeff[j].conjugate()
    heights=[z.real for z in acb.dft(coeff,inverse=True)]
    assert max(s.lower() for s in heights)>scalar(".230")
    assert min(s.upper() for s in heights)<scalar("-.328")
    # Each triple is a fixed level, the side to retain, and the cutoff width.
    cuts=[("-.020",-1,".080"),(".020",1,".095"),(".230",-1,".230"),("-.328",1,".290")]
    samples=[(scalar(h),s,scalar(w)) for h,s,w in cuts]
    masses=[arb(0) for _ in cuts]
    energy=arb(0)
    diam=2*arb.pi()/n
    du=arb(diam/2,(diam/2).abs_upper())
    for j in range(n):
        row=[v[j] for v in jets]
        fields=[]
        for i in (0,1):
            val=row[4]/factorial(4-i)
            for u in range(3,i-1,-1):
                val=val*du+row[u]/factorial(u-i)
            err=arb(0,(tail*diam**(5-i)/factorial(5-i)).abs_upper())
            fields.append(val+acb(err,err))
        p,q=fields
        g=abs(p)
        assert g>0
        k=(q/p).imag/g
        energy+=(k**2*g*diam/2).upper()
        uncertain_height=heights[j]+arb(0,(g*diam).abs_upper())
        for i,(level,sign,radius) in enumerate(samples):
            lower=(sign*(uncertain_height-level)/radius).lower()
            if lower>0:
                c=arb(1) if lower>1 else lower.min(arb(1)).lower()
                masses[i]+=(c**2*g*diam).lower()
    upper_energy=int(float(energy.upper()))+1
    assert energy<upper_energy
    result=[]
    for (level,sign,radius),mass in zip(cuts,masses):
        lower_mass=int(float(mass.lower())*1000)-1
        m=arb(lower_mass)/1000
        assert m>0 and mass>m
        a=(2*arb(upper_energy)).sqrt()
        b=2/scalar(radius)
        J=2/b**2*(b*m.sqrt()-a*(1+b*m.sqrt()/a).log())
        assert J>0
        time=J**2/upper_energy
        safe=int(float(time.lower())*10**9)-1
        assert time>arb(safe)/10**9
        result.append(dict(level=level,sign=sign,cutoff_width=radius,
                           mass_lower=str(Fraction(lower_mass,1000)),
                           positive_mass_through_time=str(Fraction(safe,10**9))))
    out=dict(candidate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),physical_scale=scale,
             cells=n,precision=ctx.prec,initial_energy_upper=upper_energy,
             actual_initial_upper_support_above=".230",actual_initial_lower_support_below="-.328",
             estimates=result)
    report=output if output is not None else here/(path.name.removesuffix('.curve.json')+'_mass.json')
    report.write_text(json.dumps(out,indent=2),'utf8')
    print(json.dumps(out),flush=True)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('candidate',type=Path)
    p.add_argument('--n',type=int,default=32768)
    a=p.parse_args()
    verify(a.candidate,a.n)
