import SolitonClassification.Limits.AngleClock

/-! # The explicit rotation formula throughout a connected component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem formula (h : 0<‖W s‖) (j : t∈spanAt W s) :
    Y t=Y s*cos (angleFrom W s t)+companion W s*sin (angleFrom W s t) ∧
    companion W t=companion W s*cos (angleFrom W s t)-Y s*sin (angleFrom W s t) := by
  let c (x : ℝ) : ℂ := cos (angleFrom W s x)
  let d (x : ℝ) : ℂ := sin (angleFrom W s x)
  let p := fun x => Y x*c x-companion W x*d x
  let q := fun x => Y x*d x+companion W x*c x
  have u := zero_derivative (f:=p) (span_convex W s) (start h) j (by
    intro x i
    have e := a.angle_d h i
    apply (((a.first (active i)).mul e.cos.ofReal_comp).sub
      ((a.second (active i)).mul e.sin.ofReal_comp)).congr_deriv
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring)
  have v := zero_derivative (f:=q) (span_convex W s) (start h) j (by
    intro x i
    have e := a.angle_d h i
    apply (((a.first (active i)).mul e.sin.ofReal_comp).add
      ((a.second (active i)).mul e.cos.ofReal_comp)).congr_deriv
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring)
  simp only [p,q,c,d,angle_self,cos_zero,sin_zero,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,sub_zero,zero_add] at u v
  have i : (sin (angleFrom W s t):ℂ)^2+(cos (angleFrom W s t):ℂ)^2=1 := by
    exact_mod_cast sin_sq_add_cos_sq _
  rw [←u,←v]
  constructor
  · linear_combination -Y t*i
  · linear_combination -companion W t*i

end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.formula
