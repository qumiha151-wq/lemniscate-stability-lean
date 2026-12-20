import SolitonClassification.Gap.RateError

/-! # Comparison of corrected and physical coordinates throughout a period. -/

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

theorem gamma_one : γ≤1 := by nlinarith only [variance]

structure Calm (s : Support) : Prop where
  tiny : s.cap≤1/10000
  slow : |s.p.b|≤1/4

theorem calm {s : ℕ → Support} (i : Intermediate (fun n => (s n).p)) :
    ∀ᶠ n in atTop, Calm (s n) := by
  filter_upwards [(cap_limit i).eventually_le_const (by norm_num : (0:ℝ)<1/10000),
    i.small.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n a b
  exact ⟨a,b⟩

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem e (t : ℝ) : s.err t≤1/10000 := (s.err_le t).trans c.tiny

theorem dilation : 3/4≤s.p.a := by
  linarith [(abs_le.mp ((Physical.defect s.p).trans c.slow)).1]

theorem x (t : ℝ) : |s.X t| ≤ 2*s.height t := by
  have w := mul_le_mul_of_nonneg_right (c.e t) (s.hp t).le
  linarith only [abs_sub_abs_le_abs_sub (s.X t) (s.A.x t),s.x_le t,s.x_error t,w,s.hp t]

theorem y (t : ℝ) : |s.Y t| ≤ 2*s.height t := by
  have w := mul_le_mul_of_nonneg_right (c.e t) (s.hp t).le
  linarith only [abs_sub_abs_le_abs_sub (s.Y t) (s.A.y t),s.y_le t,s.y_error t,w,s.hp t]

theorem w (t : ℝ) : s.A.w t/2≤s.W t ∧ s.W t≤2*s.A.w t := by
  have z := mul_le_mul_of_nonneg_left (c.e t) (s.wp t).le
  obtain ⟨i,j⟩ := abs_le.mp (s.w_error t)
  constructor <;> linarith only [i,j,z,s.wp t]

theorem wp (t : ℝ) : 0<s.W t := (div_pos (s.wp t) two_pos).trans_le (c.w t).1

theorem h (t : ℝ) : s.height t ≤ 2*(1+|s.X t|+|s.Y t|) := by
  have z := mul_le_mul_of_nonneg_right (c.e t) (s.hp t).le
  have u := abs_sub_abs_le_abs_sub (s.A.x t) (s.X t)
  have v := abs_sub_abs_le_abs_sub (s.A.y t) (s.Y t)
  rw [abs_sub_comm (s.A.x t)] at u
  rw [abs_sub_comm (s.A.y t)] at v
  linarith only [z,s.x_error t,s.y_error t,u,v,show s.height t=1+|s.A.x t|+|s.A.y t| from rfl,s.hp t]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.w
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.h
