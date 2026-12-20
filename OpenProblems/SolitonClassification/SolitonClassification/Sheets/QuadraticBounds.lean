import SolitonClassification.Sheets.SecantBounds

/-! # A parabolic lower bound controls both endpoints of every secant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

theorem quadratic_rate {F : ℝ → ℝ} {I : Set ℝ} {a b c k : ℝ}
    (d : Differentiable ℝ F) (j : Convex ℝ I) (u : a∈I) (v : b∈I)
    (l : 0<c) (h : ∀ t∈I, 6*c*t^2-k ≤ deriv F t) :
    c*a^2-k ≤ rate F a b := by
  have g : Differentiable ℝ (cubic c k) := fun t => (cubic_d ..).differentiableAt
  obtain ⟨t,m,e⟩ := rate_point (d.sub g) j u v
  change rate (fun t => F t-cubic c k t) a b=deriv (F-cubic c k) t at e
  rw [rate_sub d _ g,cubic_rate,((d t).hasDerivAt.sub (cubic_d c k t)).deriv] at e
  linarith [h t m,mul_nonneg l.le (sq_nonneg (a+b)),mul_nonneg l.le (sq_nonneg b)]

theorem quadratic_abs {F : ℝ → ℝ} {I : Set ℝ} {a C ε : ℝ}
    (d : Differentiable ℝ F) (j : Convex ℝ I) (u : a∈I) (v : (0:ℝ)∈I)
    (l : 0<C) (h : ∀ t∈I, |deriv F t| ≤ C*(t^2+ε)) :
    |F a-F 0| ≤ C*(a^2+ε)*|a| := by
  have w := j.ordConnected.uIcc_subset v u
  obtain ⟨t,m,e⟩ := rate_point d (convex_uIcc (0:ℝ) a) left_mem_uIcc right_mem_uIcc
  have r : t^2≤a^2 := by
    rcases mem_uIcc.mp m with z|z
    · exact pow_le_pow_left₀ z.1 z.2 2
    · nlinarith [z.1,z.2]
  rw [←rate_mul,sub_zero,abs_mul,e]
  exact mul_le_mul_of_nonneg_right ((h t (w m)).trans
    (mul_le_mul_of_nonneg_left (by linarith) l.le)) (abs_nonneg _)

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.quadratic_rate
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.quadratic_abs
