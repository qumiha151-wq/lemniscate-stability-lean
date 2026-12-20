import SolitonClassification.Gap.BilinearErrors

/-! # Explicit error constants for both scalar rates. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem mass (t : ℝ) :
    |s.vL t|≤16*s.A.w t*s.height t*|s.p.b|+81*s.A.w t*s.err t*s.height t^3 := by
  have u := mul_le_mul (c.vw t) (c.above t) (one_pos.trans_le (s.sq_one t)).le
    ((abs_nonneg _).trans (c.vw t))
  have v := (abs_add_le _ _).trans (add_le_add (c.torque t) (c.coupled t))
  have k := mul_le_mul (mul_le_mul_of_nonneg_right (c.w t).2 (by norm_num : (0:ℝ)≤2))
    v (abs_nonneg _) (mul_nonneg (mul_pos two_pos (s.wp t)).le zero_le_two)
  rw [s.mass_rate]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (s.W t*2),abs_of_pos (mul_pos (c.wp t) two_pos),Support.ew,
    abs_of_pos (one_pos.trans_le (s.sq_one t))]
  linarith only [u,k]

theorem impulse_error (t : ℝ) :
    |s.vI t-s.W t*(s.p.b*γ)|≤12*budget*s.ε*s.height t^3 := by
  apply (c.impulse t).trans (le_of_eq _)
  rw [mul_assoc 12 (s.A.w t),s.error_product]
  ring

theorem mass_error (t : ℝ) :
    |s.vL t|≤16*ceiling*|s.p.b|+81*budget*s.ε*s.height t^4 := by
  have q := s.rh t
  have v : s.A.w t*s.height t≤ceiling := by
    rw [←s.eq,sq,mul_assoc]
    exact (mul_le_of_le_one_left (mul_pos (s.rp t) (s.hp t)).le (s.high t)).trans q
  apply (c.mass t).trans
  rw [mul_assoc 81 (s.A.w t),s.error_product]
  linarith only [mul_le_mul_of_nonneg_right v (abs_nonneg s.p.b)]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.mass
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.mass_error
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.impulse_error
