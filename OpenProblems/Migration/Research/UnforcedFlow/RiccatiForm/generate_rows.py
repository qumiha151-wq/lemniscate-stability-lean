"""Regenerate the 454 curvature and curvature-gradient margin rows from frozen transcripts."""
from argparse import ArgumentParser
from base64 import b64decode
from fractions import Fraction
from hashlib import sha256
import json
import lzma
from pathlib import Path

p=ArgumentParser(description=__doc__)
p.add_argument("--inputs",type=Path)
p.add_argument("--output",type=Path,required=True)
p.add_argument("--check",action="store_true")
opts=p.parse_args()
D=2**48
class Value:
    def __init__(self,s):
        a,b=Fraction(s),Fraction(float(s))
        self.high=max(a,b)
        self.low=min(a,b)
def read(n,expected):
    if opts.inputs is None:
        encoded=Path(__file__).resolve().parent/("inputs-"+n+".xz.b64")
        raw=lzma.decompress(b64decode(encoded.read_bytes()))
    else:
        raw=(opts.inputs/(n+".json")).read_bytes()
    assert sha256(raw).hexdigest()==expected,n
    return json.loads(raw,parse_float=Value)["rows"]
def up(x):
    v=(x.high if isinstance(x,Value) else Fraction(x))*D
    return -((-v.numerator)//v.denominator)
def down(x):
    v=(x.low if isinstance(x,Value) else Fraction(x))*D
    return v.numerator//v.denominator
def rows():
    caps=read("curvature_caps","5a030e22d879465f7bfd4164f3d4f14451923b0dca0197ee829e9ad46fbc90f5")
    shape=read("physical_tube","6895eaa17f0f16cf9c0a934ef6a4d55ef07817106fe4fbd6fc1f7d589c044ef3")
    assert len(caps)==len(shape)==454
    for n,(c,s) in enumerate(zip(caps,shape)):
        assert (c["i"],c["j"])==(s["i"],s["j"])==divmod(n,2)
        k,w=map(up,c["reference"][:2])
        a,b=map(up,c["curvature_box"])
        m=down(s["physical_margin"])
        assert min(k,w,a,b,m)>=0
        cross=7*(k*b+(w+b)*a)*D**2
        assert (2*w+b)*b*D**2+10*(k+a)**3*a+cross<2*m*D**3
        assert 5*(2*k+a)*a*D**2+cross<2*m*D**3
        yield f"  ⟨{k}, {w}, {a}, {b}, {m}⟩"
prefix="""import Migration.RiccatiIntegerRows

namespace MigrationGeometry.NormalJacobi.RiccatiRows

/-- Exact dyadic upper curvature, gradient and tube bounds and lower spectral margins,
in the order of the physical comparison slabs. -/
def rows : List Row := [
"""
suffix="""]

theorem number_of_slabs : rows.length=454 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every_row_checked : rows.all admissible=true := by decide +kernel

/-- All real fields satisfying the row's recorded enclosures obey the two
diagonal perturbation tests on that slab. -/
theorem certified_tube_coefficients {q : Row} (member : q∈rows) {k K w W : ℝ}
    (baseK : |k|≤val q.k) (baseW : |w|≤val q.w)
    (deltaK : |K-k|≤val q.dk) (deltaW : |W-w|≤val q.dw) :
    ((W^2-w^2)/2-(5/4)*(K^4-k^4)+|7*(K*W-k*w)|/2 ≤ val q.margin) ∧
    ((5/2)*(K^2-k^2)+|7*(K*W-k*w)|/2 ≤ val q.margin) :=
  physical_coefficients q (List.all_eq_true.mp every_row_checked q member) baseK baseW deltaK deltaW

end MigrationGeometry.NormalJacobi.RiccatiRows
#print axioms MigrationGeometry.NormalJacobi.RiccatiRows.certified_tube_coefficients
"""
encoded=(prefix+",\n".join(rows())+suffix).encode()
if opts.check:
    assert opts.output.read_bytes()==encoded
else:
    opts.output.write_bytes(encoded)
print("454 slabs",sha256(encoded).hexdigest())
