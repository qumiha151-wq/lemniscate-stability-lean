import SolitonClassification.Limits.AxisDirection

/-! # The position of the limiting ellipse expressed in the stress angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

variable {σ : ℝ} (h : Signed Y W σ)
include e h

theorem along (s : ℝ) :
    Y s= ((D*radius W s:ℝ):ℂ)*
      (((sin (polar Y W s)/ratio Y:ℝ):ℂ)-
        ((σ*ratio Y*cos (polar Y W s):ℝ):ℂ)*Complex.I)*axis W 0 := by
  have d := e.ratio_bounds.1
  obtain ⟨a,b⟩ := Bearing.point d (angleFrom W 0 s)
  rw [←e.weight] at a b
  have v : sin (angleFrom W 0 s)=radius W s*sin (polar Y W s)/ratio Y := by
    rw [polar,b,mul_div_cancel_left₀ _ d.ne']
  rw [(e.2.2.2.2.2.2 s).2.1,h.2,e.initial,v,←a,polar]
  push_cast
  ring

theorem relative (s : ℝ) :
    axis W s*conj (axis W 0)=spin (σ*polar Y W s) := by
  rw [e.direction h s,mul_assoc,Complex.mul_conj',axis_unit (e.live 0),Complex.ofReal_one,
    one_pow,mul_one]

theorem quotient (s : ℝ) :
    Y s*conj (axis W s)=((D*radius W s:ℝ):ℂ)*
      (((sin (polar Y W s)/ratio Y:ℝ):ℂ)-
        ((σ*ratio Y*cos (polar Y W s):ℝ):ℂ)*Complex.I)*
      conj ((cos (polar Y W s):ℂ)+((σ*sin (polar Y W s):ℝ):ℂ)*Complex.I) := by
  rw [e.along h s,mul_assoc _ (axis W 0),←spin_sign h.1,←e.relative h,map_mul,
    starRingEnd_self_apply,mul_comm (conj (axis W s))]

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.along
#print axioms ClosedSimilarity.Limits.Ellipse.relative
#print axioms ClosedSimilarity.Limits.Ellipse.quotient
