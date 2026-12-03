"""Check every true fractional return node against radial and polar-angle bounds."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
base = here.parent/"rational_rotating_51_50"
if not base.is_dir():
    base = here.parent/"RationalRotationFifty"
sys.path.insert(0,str(base))
import trajectory
from validated_metric_shoot import step, ROWS
from flint import arb, arb_poly, ctx


def state_step(state, h, order):
    # The scalar polynomial operations are the scalar part of the pinned
    # kernel step. The other operations in that kernel only write variations.
    polys = [arb_poly([x]) for x in state]
    k,u,p,q,b,theta = polys
    bval = state[4]
    for n in range(order):
        k2 = k*k
        k3 = k2*k
        kq = k*q
        kp = k*p
        coeff = [8*u[n],-k3[n]/16-p[n]/8-bval*q[n]/8,-kq[n],
                 kp[n]+(1 if n==0 else 0),arb(0),k[n]]
        for poly,c in zip(polys,coeff):
            poly[n+1] = c/(n+1)
    return [poly(h).mid() for poly in polys]


def check(sign, full):
    if not __debug__:
        raise RuntimeError("Use ordinary Python assertion checking.")
    ctx.dps = 85
    certificate = json.loads((base/"certificate.json").read_bytes())
    for name,digest in certificate["files"].items():
        assert trajectory.digest(base/name) == digest
    assert trajectory.digest(trajectory.source) == certificate["kernel_sha256"]
    assert certificate["kernel_sha256"] == "f9d9c04b663e7ee1f3eeeb3bff2b7c7203b16b399329e6c387726a7e027b8049"
    seed = json.loads((base/"frozen.json").read_bytes())
    k,p,half,alpha,b = map(arb,seed["center"])
    e,g = map(arb,seed["phase"])
    state = [x.mid() for x in (k,alpha*e/8,p,alpha*g,b,arb(0))]
    sensitivity = [[arb(int(i==j)) for j in range(5)] for i in ROWS]
    report = json.loads((base/("plus.json" if sign==1 else "minus.json")).read_bytes())
    step_size = sign*half/report["n"]
    eps = arb("1e-18")
    half_grid = (half+arb("1e-30"))/(2*report["n"])
    min_radius,max_radius = arb(100),arb(0)
    previous,angle = None,arb(0)
    for j in range(report["n"]+1):
        p,q = [state[i]+arb(0,eps) for i in (2,3)]
        radius = (p*p+q*q).sqrt()
        min_radius = min_radius.min(radius)
        max_radius = max_radius.max(radius)
        if previous is not None:
            oldp,oldq=previous
            dot=q*oldq+p*oldp
            assert dot > 0
            angle += ((p*oldq-q*oldp)/dot).atan()
        previous=p,q
        if j == report["n"]:
            break
        if full:
            state,sensitivity,_,_ = step(state,sensitivity,step_size,report["order"])
        else:
            state = state_step(state,step_size,report["order"])
    assert [x.str(75) for x in state] == report["endpoint"]
    assert min_radius-half_grid > arb(".373") and max_radius+half_grid < arb("6.899")
    assert (9+1/arb(".373"))*(half+arb("1e-30"))/report["n"] < arb.pi()/2
    if sign == 1:
        assert min_radius < arb(".378") and max_radius > arb("6.894")
    out=dict(sign=sign,points=report["n"]+1,minimum_node_radius=min_radius.str(60),
             maximum_node_radius=max_radius.str(60),half_grid=half_grid.str(55),
             angle_increment=angle.str(64),centre_cert_sha256=trajectory.digest(base/"certificate.json"),
             grid_sha256=certificate["files"]["plus.json" if sign==1 else "minus.json"])
    data=(json.dumps(out,indent=2)+"\n").encode()
    name="radial_plus.json" if sign==1 else "radial_minus.json"
    (here/name).write_bytes(data)
    print(name,hashlib.sha256(data).hexdigest(),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("sign",type=int,choices=(-1,1))
    parser.add_argument("--full",action="store_true",help="also propagate all 25 variation entries using the original kernel")
    options=parser.parse_args()
    check(options.sign,options.full)
