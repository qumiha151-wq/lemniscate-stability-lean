"""Validate connected time slabs, with a rational real-symmetric recentering."""
import argparse, json
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from high_order_slab import Fourier, ctx, input_center, slab, acb, arb, real, round_ball_up

def recenter(value,ell):
    modes=[];err=arb(0);h=ell**4
    for j in range(value.d+1):
        i=value.d+j
        point=acb(value.p[i].real.mid(),value.p[i].imag.mid() if j else 0)
        weight=real(max(Q(1),h*j**4))
        err+=abs(value.p[i]-point)*weight
        if j:err+=abs(value.p[value.d-j]-point.conjugate())*weight
        modes.append(point)
    y=Fourier(value.d,[a.conjugate() for a in reversed(modes[1:])]+modes)
    return y,round_ball_up(err,10**66)

def run(path,steps,degree,cut,ell,save):
    ctx.prec=260
    raw=path.read_bytes();initial,err=input_center(raw)
    records=[];clock=Q(0);physical=Q(0);h=ell**4
    for n in range(steps):
        report,end=slab(initial,err,degree,cut,ell)
        if report['result'] is None:break
        checked=report['result'];clock+=Q(checked['log_scale_upper'])
        # For x <= m, exp(-x) >= (1-x/m)^m.
        parts=1+int(8*clock)
        physical+=8**4*h*(1-4*clock/parts)**parts
        initial,rounding=recenter(end,ell)
        err=Q(checked['angle_error_sup'])+rounding
        records.append(dict(index=n,report=report,endpoint_rounding=str(rounding)))
        out=dict(input_sha256=sha256(raw).hexdigest(),degree=degree,cut=cut,ell=str(ell),
            verified_steps=len(records),normalized_time=str(h*len(records)),physical_time_lower=str(physical),
            last_weighted_angle_error_upper=str(err),slabs=records)
        save.write_bytes((json.dumps(out,indent=2)+'\n').encode())
        print(n+1,float(err),float(physical),flush=True)
    if not records:raise SystemExit('Initial contraction failed')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--steps',type=int,required=True);p.add_argument('--degree',type=int,default=5)
    p.add_argument('--cut',type=int,default=2100);p.add_argument('--ell',type=Q,default=Q(7,16384))
    a=p.parse_args();run(a.input,a.steps,a.degree,a.cut,a.ell,a.output)
