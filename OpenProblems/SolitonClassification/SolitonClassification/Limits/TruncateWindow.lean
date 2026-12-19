import SolitonClassification.Limits.PeriodWidth

/-! # Truncate an arbitrary support period without losing the limiting half arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem cap_converges {u : ℕ → ℝ} (b : ∀ n, (p n).SupportLap (u n))
    (j : ∀ n, ¬(p n).TwoRoots) :
    Tendsto (fun n => min (halfLength (ratio Y)) (u n)) atTop (𝓝 (halfLength (ratio Y))) := by
  apply tendsto_order.mpr
  refine ⟨fun k h => ?_,fun k h => Eventually.of_forall fun n =>
    (min_le_left _ _).trans_lt h⟩
  by_contra g
  have v : ∃ᶠ n in atTop, u n∈Icc 0 k := (not_eventually.mp g).mono fun n r =>
    ⟨(b n).positive.le,le_of_not_gt (fun i => r (lt_min h i))⟩
  obtain ⟨L,l,φ,i,t⟩ := isCompact_Icc.tendsto_subseq' v
  exact h.not_ge (((a.extract i).width t (fun n => b (φ n)) (fun n => j (φ n))).trans l.2)

theorem cut_limit {s t : ℝ} (h : HalfArc Y W s t)
    {u : ℕ → ℝ} (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, ¬(p n).TwoRoots) :
    Tendsto (fun n => min t (s+u n)) atTop (𝓝 t) := by
  have k := (a.cap_converges b j).const_add s
  simpa only [←h.extent,←min_add_add_left,add_sub_cancel] using k

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.cut_limit
