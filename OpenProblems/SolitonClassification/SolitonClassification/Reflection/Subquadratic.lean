import SolitonClassification.Reflection.ExactWindow

/-! # The ellipse approximation holds on any subquadratic number of support laps -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem subquadratic {d : ℝ} (r : Attains a d X M N) {n : ℕ → ℕ}
    (b : Tendsto (fun j : ℕ => (n j:ℝ)/(j:ℝ)^2) atTop (𝓝 0)) :
    fits a P X n := by
  have u : Tendsto (shift P) atTop (𝓝 d) := r.turns.congr' (s.actual.mono fun _ e => e.symm)
  have v := ((b.mul u.abs).mul_const π).mul_const D
  simp only [zero_mul] at v
  apply windows s
  refine squeeze_zero' ?_ ?_ v
  · have := D_pos
    filter_upwards with j
    positivity
  filter_upwards [eventually_gt_atTop 0] with j h
  have l : (j:ℝ)^2≠0 := by positivity
  have k : (n j:ℝ)/(j:ℝ)^2*|shift P j| *π=(n j:ℝ)*|(P j).turn-π| := by
    rw [shift,abs_mul,abs_of_nonneg (sq_nonneg _),div_sub_one Real.pi_ne_zero,
      abs_div,abs_of_pos Real.pi_pos]
    field_simp
  rw [k,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (loss_le _) D_pos.le) (by positivity)

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.subquadratic
