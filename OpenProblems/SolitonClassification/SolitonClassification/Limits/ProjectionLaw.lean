import SolitonClassification.Limits.HighProfile

/-! # The real normal-velocity equation in complex coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def X := p.c.lowBendingCurve.curve
def T := p.c.lowBendingCurve.tangent

theorem projection (s : ℝ) :
    (p.c.force s:ℂ)*Complex.I*p.T s=(p.T s^2*conj (p.D*p.X s)-p.D*p.X s)/2 := by
  have h := p.law s
  rw [p.c.positionForce_eq] at h
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport] at h
  have e := p.c.unit s
  rw [h]
  apply Complex.ext <;>
    simp only [T,D,X,ClosedUnitFrenetCurve.lowBendingCurve,Complex.div_ofNat_re,
      Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
      Complex.I_re,Complex.I_im,sq]
  · linear_combination -(p.a*p.c.x s-p.b*p.c.y s)/2*e
  · linear_combination -(p.a*p.c.y s+p.b*p.c.x s)/2*e

theorem scaled_projection (s : ℝ) :
    (↑(p.c.force s/p.A):ℂ)*Complex.I*p.T s=
      (p.T s^2*conj (p.D*(p.X s/p.A))-p.D*(p.X s/p.A))/2 := by
  rw [Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,p.projection,
    ←mul_div_assoc,map_div₀,Complex.conj_ofReal]
  ring

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.projection
#print axioms ClosedSimilarity.Limits.Profile.scaled_projection
