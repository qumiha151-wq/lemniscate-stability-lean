"""Outward-rounded checks of the three numerical inputs in SixfoldShootingBox.lean."""
from pathlib import Path
from hashlib import sha256
import json
import sys

here=Path(__file__).resolve().parent
for path in (here.parent/'TwoInflectionProfiles',here.parent/'two_inflection_profiles'):
    if (path/'certify.py').is_file():
        sys.path.insert(0,str(path));break
from certify import arb, ctx, evolve, field, profiles, exactbounds
import certify


def main():
    ctx.prec=192
    phi,initial=profiles[4]
    r=arb(1)/2**18; order=16; steps=256
    center,_,_,_=evolve(initial,arb(0),steps,order)
    end,_,boxes,_=evolve(initial,r,steps,order,True)
    margin=arb(1)/100
    for z in boxes:
        k,v,p,q,_=z
        assert abs(k)+margin<=arb(17)/2 and abs(v/8)+margin<=arb(9)/2
        assert abs(p)+margin<=arb(17)/2 and abs(q)+margin<=arb(17)/2
        assert margin<=arb(1)/50
    residual=[center[1],center[3],center[4]-arb.pi()/6]
    assert all(abs(f)<=r/16 for f in residual)
    velocity=field(end[:5]);inds=(1,3,4)
    J=[[end[i+5],end[i+10],velocity[i]] for i in inds]
    ref=[[358,7862,6140],[-718,3738,2533],[23,-3242,-2217]]
    error=[[abs(x-arb(v)/1000) for x,v in zip(row,rr)] for row,rr in zip(J,ref)]
    assert all(e<=arb(1)/100 for row in error for e in row)
    data=dict(decimal_center=initial,radius='2^-18',steps=steps,order=order,precision=ctx.prec,
              physical_integrator_sha256=sha256(Path(certify.__file__).read_bytes()).hexdigest(),
              strict_outer_tube_margin='1/100',center_residual=[exactbounds(f) for f in residual],
              terminal_jacobian=[[exactbounds(e) for e in row] for row in J],
              absolute_jacobian_errors=[[exactbounds(e) for e in row] for row in error],reference_numerators=ref,
              reference_denominator=1000,entry_tolerance='1/100',center_tolerance='2^-22')
    (here/'sixfold_bounds.json').write_text(json.dumps(data,indent=2)+'\n')
    print('Verified the full enlarged tube, all three center residuals and all nine Jacobian entries.')


if __name__=='__main__':main()
