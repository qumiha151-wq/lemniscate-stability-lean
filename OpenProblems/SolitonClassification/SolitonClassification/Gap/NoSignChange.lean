import SolitonClassification.Gap.PeriodicBarrier

/-! # Nonvanishing and a uniform lower bound for the signed normalized impulse. -/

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

structure Directed (s : Support) : Prop extends Calm s where
  lower : ∀ t, s.ν/16< |s.key t|

theorem Calm.directed {s : Support} (c : Calm s) (h : s.margin≤1/128) : Directed s := by
  refine ⟨c,periodic_barrier s.νp s.lp s.key_period s.guard_period c.key_d s.guard_d ?_ ?_⟩
  · intro t
    exact (c.guard_le t).trans (by linarith only [mul_le_mul_of_nonneg_left h s.νp.le])
  · intro t i
    rw [abs_mul,abs_of_pos (s.sp t)]
    exact mul_lt_mul_of_pos_left (c.guard_strict i) (s.sp t)

theorem eventually_directed {s : ℕ → Support} (i : Intermediate (fun n => (s n).p)) :
    ∀ᶠ n in atTop, Directed (s n) := by
  filter_upwards [calm i,(margin_limit i).eventually_le_const
    (by norm_num : (0:ℝ)<1/128)] with n c h
  exact c.directed h

namespace Directed
variable {s : Support} (d : Directed s)
include d

theorem vertical (t : ℝ) : s.ν*s.height t≤160*s.rad t*|s.Y t| := by
  have r := d.root_pos t
  have a := (d.lower t).le
  rw [Support.key,abs_div,abs_of_pos r,le_div_iff₀ r,Support.impulse,abs_mul,abs_of_pos (d.wp t)] at a
  have b := mul_le_mul_of_nonneg_right (d.w t).2 (abs_nonneg (s.Y t))
  rw [←s.eq] at b
  apply le_of_mul_le_mul_left _ (s.rp t)
  linarith only [a,b,mul_le_mul_of_nonneg_left (d.root_low t) s.νp.le]

theorem y_ne (t : ℝ) : s.Y t≠0 := by
  intro h
  have j := d.vertical t
  rw [h,abs_zero,mul_zero] at j
  exact (mul_pos s.νp (s.hp t)).not_ge j

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.eventually_directed
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.vertical
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.y_ne
