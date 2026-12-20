import SolitonClassification.Reflection.MacroscopicSpeed

/-! # Quantitative convergence of the physical arclength clocks on compact intervals -/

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

namespace Timing
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem clock_bound {δ : ℝ} (d : 0<δ) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |time a t-(P j).clock t/(X j).A|≤δ*|t| := by
  filter_upwards [Metric.tendstoUniformly_iff.mp (speeds s) _ d] with j k t
  let f (x : ℝ) := time a x-(P j).clock x/(X j).A
  let g (x : ℝ) := density a x-(P j).speed x/(X j).A
  have v (x : ℝ) : HasDerivAt f (g x) x :=
    (time_d s.ratio x).sub (((P j).clock_d x).div_const _)
  have y : ‖f t-f 0‖≤δ*‖t-0‖ :=
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (v x).hasDerivWithinAt)
      (fun x _ => (by rw [←dist_eq_norm];exact (k x).le)) (mem_univ _) (mem_univ _)
  simpa only [f,time_zero,(P j).clock_zero,zero_div,sub_zero,Real.norm_eq_abs] using y

theorem clock_local {B : ℝ} {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t|≤B → |time a t-(P j).clock t/(X j).A|<ε := by
  have p : 0 < |B|+1 := by positivity
  filter_upwards [clock_bound s (div_pos i p)] with j v t k
  apply (v t).trans_lt
  apply lt_of_lt_of_eq _ (div_mul_cancel₀ ε p.ne')
  exact mul_lt_mul_of_pos_left (by linarith [le_abs_self B]) (div_pos i p)

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.clock_bound
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.clock_local
