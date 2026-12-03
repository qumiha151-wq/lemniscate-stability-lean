"""Enclose the true transverse multipliers throughout the certified angle window."""
import json
from trajectory import arb, ctx, digest, here
from flint import arb_mat


def check():
    if not __debug__:
        raise RuntimeError("Use ordinary Python assertion checking.")
    ctx.dps = 85
    cert = json.loads((here/"certificate.json").read_bytes())
    for name,sha in cert["files"].items():
        assert digest(here/name) == sha
    K=I=arb(20000)
    L,H,T=map(arb,(18,4,32))
    displacement = arb(cert["family_displacement"])
    movement = (T*(4*K)*(4*I)*H*(4*K)**2+L*4*K)*displacement
    sides = []
    inflation = []
    for name in ("plus.json","minus.json"):
        rep = json.loads((here/name).read_bytes())
        jump = I*arb(rep["mjump"])
        enlarge = movement+K*(T*I*H*K*K*arb("1e-42")+jump).expm1()
        sides.append(arb_mat([[arb(x)+arb(0,enlarge) for x in row[:4]] for row in rep["matrix"][:4]]))
        inflation.append(enlarge.str(65))
    samples = ["-2000","-1000","-.02","-.01",".03",".05"]
    signs = {}
    for x,sign in zip(samples,[1,-1,-1,1,1,-1]):
        det = (sides[0]-arb(x)*sides[1]).det()
        assert det*sign > 0,(x,det)
        signs[x] = dict(sign=sign,determinant=det.str(65))
    report = dict(inflations=inflation,signs=signs,neutral=1,stable_dimension=2,unstable_dimension=1,
                  certificate_sha256=digest(here/"certificate.json"))
    (here/"hyperbolic.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    check()
