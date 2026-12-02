"""Close a finite Fourier angle at more than 90 decimal digits in the equiarclength chart."""
from pathlib import Path
import sys,json,argparse
from fractions import Fraction
from hashlib import sha256
from math import factorial
here=Path(__file__).resolve().parent
from flint import arb,acb,ctx
import numpy as np

def dyadic_near(x,D):
    return int((x.mid()*D).floor().unique_fmpz())
def upper_q(x,D):
    return int((x.upper()*D).ceil().unique_fmpz())
def certify(seed,mesh=65536,at_center=None):
    ctx.prec=486;N=mesh;D=seed['denominator'];deg=seed['degree'];h=arb(1)/200
    v=[acb(0) for _ in range(N)];v[0]=arb(seed['constant'])*N/D
    M=arb(0)
    for k,(aa,bb) in enumerate(zip(seed['cosine'],seed['sine']),1):
        v[k]=acb(arb(aa),-arb(bb))*N/D
        M+=arb(abs(aa)+abs(bb))/D*(h*k).sinh()
    base=[acb(0,x.real).exp() for x in acb.dft(v,inverse=True)];del v
    modes=seed['correction_basis'];weights=[]
    for trig,k in modes:
        v=[acb(0)]*N;v[k]=acb(N,0)
        roots=acb.dft(v,inverse=True)
        weights.append([r.real if trig=='cos' else r.imag for r in roots])
    # This bound applies uniformly to every dyadic Newton centre actually used.
    cap=arb(1)/1000
    mu=M+sum(cap*(h*k).cosh() for _,k in modes)
    tail=2*mu.exp()/((N*h).exp()-1)
    d_tail=tail*(h*max(k for _,k in modes)).cosh()
    C=2**410;pi=list(at_center) if at_center is not None else [0,0]
    def read(center):
        p1=arb(center[0])/C;p2=arb(center[1])/C;assert abs(p1)<cap and abs(p2)<cap
        s=acb(0);s1=acb(0);s2=acb(0)
        for w,b,c in zip(base,weights[0],weights[1]):
            v=w*acb(0,p1*b+p2*c).exp();s+=v;s1+=b*v;s2+=c*v
        s/=N;j1=acb(0,1)*s1/N;j2=acb(0,1)*s2/N
        inflate=lambda z,r:acb(z.real+arb(0,r.abs_upper()),z.imag+arb(0,r.abs_upper()))
        return inflate(s,tail),inflate(j1,d_tail),inflate(j2,d_tail)
    hist=[]
    for _ in range(7):
        s,j1,j2=read(pi);F=max(abs(s.real).upper(),abs(s.imag).upper());hist.append(str(F))
        det=j1.real*j2.imag-j2.real*j1.imag
        assert not det.contains(0)
        I=((j2.imag/det,-j2.real/det),(-j1.imag/det,j1.real/det))
        K=max(sum(abs(v) for v in row).upper() for row in I)
        r=arb(1)/10**100
        if K*F<(r/2) and 4*K*r<arb(1)/2:break
        for j,row in enumerate(I):
            delta=row[0]*s.real+row[1]*s.imag
            pi[j]=dyadic_near(arb(pi[j])/C-delta,C)
    else:raise RuntimeError('Newton centre was not sufficiently accurate')
    # In the infinity norm each entry of DF moves by at most 2r on this ball,
    # since each scalar second derivative has absolute value at most one.
    Wfac=sum(1+k*k for _,k in modes)
    return dict(center_numerators=pi,center_denominator=C,exact_root_box_radius_denominator=10**100,
                fourier_X_error_upper_fraction=[Wfac,10**100],grid=N,precision_bits=ctx.prec,
                strip_width=[1,200],integrand_strip_log_bound=str(mu),trapezoidal_error_bound=str(tail),
                jacobian_inverse_infinity_norm_upper_millionths=upper_q(K,10**6),
                residual_upper_units_1e125=upper_q(F,10**125),newton_residual_history=hist,
                contraction_verified=True)
if __name__=='__main__':
    cli=argparse.ArgumentParser();cli.add_argument('source',nargs='?',default='closure500')
    a=cli.parse_args();f=here/(a.source+'.angle.json');s=json.loads(f.read_bytes());old=s['closure']
    c=certify(s,old['grid'],at_center=old['center_numerators'])
    assert c['center_numerators']==old['center_numerators'] and c['contraction_verified']
    print('Certified angular Wiener error upper fraction',c['fourier_X_error_upper_fraction'])
