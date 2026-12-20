import SolitonClassification.Counting.InflectionsToPoints

/-! # A moving mean-value point for rescaled arcs. -/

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

namespace Counting
open Series

open LocalArc

variable {x : ℕ → ℝ}

theorem small_mean (F : ℕ → ℝ → ℝ) (p : ∀ᶠ n in atTop, Differentiable ℝ (F n))
    (v : Tendsto x atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ (∀ n, |u n| ≤ |x n|) ∧
      ∀ᶠ n in atTop, F n (x n)-F n 0=deriv (F n) (u n)*x n := by
  have q (n : ℕ) : ∃ t, |t| ≤ |x n| ∧ (Differentiable ℝ (F n) →
      F n (x n)-F n 0=deriv (F n) t*x n) := by
    by_cases w : Differentiable ℝ (F n)
    · obtain ⟨s,h,e⟩ := rate_point w (convex_Icc (-|x n|) |x n|)
        (show (0:ℝ)∈Icc _ _ from abs_le.mp (by rw [abs_zero];exact abs_nonneg _))
        (abs_le.mp (le_refl |x n|))
      refine ⟨s,abs_le.mpr h,fun _ => ?_⟩
      rw [←e,←rate_mul (F n) 0 (x n),sub_zero]
    · exact ⟨x n,le_rfl,fun r => (w r).elim⟩
  choose u a b using q
  have z := v.abs
  rw [abs_zero] at z
  refine ⟨u,?_,a,p.mono b⟩
  have m := z.neg
  rw [neg_zero] at m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le m z
    (fun n => (abs_le.mp (a n)).1) (fun n => (abs_le.mp (a n)).2)

theorem substitute_zero {P : ℕ → ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun t => P t.1 t.2) (focus 0) (𝓝 A)) (v : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => P n (x n)) atTop (𝓝 A) :=
  h.comp (tendsto_id.prodMk v)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.small_mean
