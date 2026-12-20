import SolitonClassification.Limits.QuarticAverage

/-! # Exact half-turn and quarter-turn quadratures -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Quartic
variable (f : Quartic)

theorem interval (a b : ℝ) :
    (∫ t in a..b, f.eval (cos (2*t)))=f.primitive b-f.primitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => f.primitive_d t)
  exact (show Continuous (fun t => f.eval (cos (2*t))) by unfold eval;fun_prop).intervalIntegrable _ _

theorem half (a : ℝ) :
    (∫ t in a..a+π, f.eval (cos (2*t)))=π*f.value := by
  rw [f.interval,primitive,primitive,mul_add 2,sin_add_two_pi,cos_add_two_pi]
  ring

theorem quarter :
    (∫ t in (0:ℝ)..π/2, f.eval (cos (2*t)))=π/2*f.value := by
  rw [f.interval,primitive,primitive,mul_div_cancel₀ _ two_ne_zero,sin_pi,mul_zero 2,sin_zero]
  ring

def cosPrimitive (t : ℝ) := -(f.b₀*t+f.b₁*t^2/2+f.b₂*t^3/3+f.b₃*t^4/4+f.b₄*t^5/5)/2

theorem cos_d (z : ℝ) : HasDerivAt f.cosPrimitive (-f.eval z/2) z := by
  have w := hasDerivAt_id' z
  apply (((((((hasDerivAt_const_mul _).add (((w.pow 2).const_mul _).div_const _)).add
    (((w.pow 3).const_mul _).div_const _)).add (((w.pow 4).const_mul _).div_const _)).add
    (((w.pow 5).const_mul _).div_const _)).neg).div_const _).congr_deriv
  norm_num [eval]
  ring

theorem sine_half (a : ℝ) :
    (∫ t in a..a+π, sin (2*t)*f.eval (cos (2*t)))=0 := by
  have v (t : ℝ) : HasDerivAt (fun t => f.cosPrimitive (cos (2*t)))
      (sin (2*t)*f.eval (cos (2*t))) t := by
    apply ((f.cos_d _).comp t ((hasDerivAt_id' t).const_mul 2).cos).congr_deriv
    ring
  have u : Continuous (fun t => sin (2*t)*f.eval (cos (2*t))) := by unfold eval;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => v t)
    (u.intervalIntegrable _ _),mul_add,cos_add_two_pi,sub_self]

end Quartic

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Quartic.half
#print axioms ClosedSimilarity.Limits.Selected.Quartic.quarter
#print axioms ClosedSimilarity.Limits.Selected.Quartic.sine_half
