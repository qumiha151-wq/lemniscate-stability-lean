import SolitonClassification.Ray.NetGrowth

/-! # Choosing the inverse time from the actual stress at a point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

def frequency (R s : ℝ) := max R (√‖x.S s‖)

theorem lower_frequency (R s : ℝ) : R ≤ x.frequency R s := le_max_left _ _

theorem upper_stress {R : ℝ} (s : ℝ) : ‖x.S s‖ ≤ (x.frequency R s)^2 := by
  have w := pow_le_pow_left₀ (Real.sqrt_nonneg ‖x.S s‖)
    (show √‖x.S s‖ ≤ x.frequency R s from le_max_right _ _) 2
  rwa [Real.sq_sqrt (norm_nonneg _)] at w

theorem active {R s α : ℝ} (p : 1 ≤ R) (a : 0 < α) (t : α ≤ 1/8)
    (y : ‖x.X s‖ ≤ 2*R^3) (d : 8*α*R^5 ≤ x.drop s) :
    α < |x.k s/x.frequency R s| ∨ α < |x.v s/(x.frequency R s)^2| := by
  let r := x.frequency R s
  have v : 0 < R := by linarith
  have h : 0 < r := v.trans_le (x.lower_frequency _ _)
  by_contra! u
  change |x.k s/r| ≤ α ∧ |x.v s/r^2| ≤ α at u
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,abs_div,abs_of_pos (by positivity : 0 < r^2),
    div_le_iff₀ (by positivity : 0 < r^2)] at u
  have l := pow_le_pow_left₀ (abs_nonneg _) u.1 2
  rw [sq_abs] at l
  have w : ‖x.S s‖ ≤ 2*α*r^2 := by
    have z := mul_le_mul_of_nonneg_right (show α ≤ 1 by linarith) (mul_nonneg a.le (sq_nonneg r))
    linarith only [x.stress_bound s,u.2,l,z,mul_pos a (sq_pos_of_pos h)]
  have f : r = R ∨ r = √‖x.S s‖ := max_choice _ _
  rcases f with f | f
  · rw [f] at w
    have b := mul_le_mul w y (norm_nonneg _) (by positivity)
    linarith only [b,x.drop_bound s,d,mul_pos a (pow_pos v 5)]
  · have e : r^2 = ‖x.S s‖ := by rw [f,Real.sq_sqrt (norm_nonneg _)]
    linarith only [e,w,mul_le_mul_of_nonneg_right t (sq_nonneg r),sq_pos_of_pos h]

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.active
