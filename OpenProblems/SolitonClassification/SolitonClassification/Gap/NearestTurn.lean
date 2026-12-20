import SolitonClassification.Gap.SignedRelative

/-! # A sign-invariant nearest-half expansion and positivity for either orientation -/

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

namespace FineTurn
variable {x h : ℕ → ℝ} (a : FineTurn x h)
include a

theorem ratio : Tendsto (fun n => (index (x n):ℝ)*π/x n) atTop (𝓝 1) := by
  have h := a.delta.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [a.active] with n t
  rw [offset,sub_div,div_self t.1,sub_sub_cancel]

theorem oriented : ∀ᶠ n in atTop, 0<(index (x n):ℝ)*x n := by
  filter_upwards [a.ratio.eventually (lt_mem_nhds zero_lt_one)] with n h
  have l := mul_pos h (sq_pos_of_ne_zero (show x n≠0 from fun i => by simp [i] at h))
  rw [sq,←mul_assoc,div_mul_cancel₀ _ (show x n≠0 from fun i => by simp [i] at h),mul_right_comm] at l
  exact pos_of_mul_pos_left l pi_pos.le

theorem nonzero : ∀ᶠ n in atTop, index (x n)≠0 := by
  filter_upwards [a.oriented] with n h
  intro i
  simp [i] at h

theorem positive (h : ∀ᶠ n in atTop, 0<x n) :
    ∀ᶠ n in atTop, (0:ℤ) < index (x n) := by
  filter_upwards [a.oriented,h] with n u v
  exact_mod_cast pos_of_mul_pos_left u v.le

theorem nearest : Tendsto (fun n => (x n/((index (x n):ℝ)*π)-1)/h n)
    atTop (𝓝 coefficient) := by
  have l := a.signed.div a.ratio one_ne_zero
  rw [div_one] at l
  apply l.congr'
  filter_upwards [a.nonzero,a.active] with n e t
  have i : (index (x n):ℝ)≠0 := by exact_mod_cast e
  have u := t.1
  have v := t.2
  simp only [Pi.div_apply,offset]
  have := pi_pos
  field_simp

end FineTurn

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.FineTurn.positive
#print axioms ClosedSimilarity.Limits.Selected.Gap.FineTurn.nearest
