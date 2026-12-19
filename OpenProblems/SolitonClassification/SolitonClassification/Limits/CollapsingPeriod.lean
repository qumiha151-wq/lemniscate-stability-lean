import SolitonClassification.Limits.MultiplePeriod

/-! # A locally uniform limit with a vanishing period is constant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem tick_pos {r : ℝ} (h : 0<r) : 0<tick r := div_pos cycle_pos h

theorem tick_limit {r : ℕ → ℝ} (h : Tendsto r atTop atTop) :
    Tendsto (fun n => tick (r n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h

theorem shifted_limit {r : ℕ → ℝ} {f : ℕ → ℝ → State} {z : State}
    (h : Tendsto r atTop atTop) (i : ∀ n, 0<r n)
    (p : ∀ n, Function.Periodic (f n) (tick (r n)))
    (d : Tendsto (fun v => f v.1 v.2) (focus 0) (𝓝 z))
    (x : ℕ → ℝ) : Tendsto (fun n => f n (x n)) atTop (𝓝 z) := by
  choose y j k using fun n => (p n).exists_mem_Ico (tick_pos (i n)) (x n) 0
  simp only [zero_add] at j
  have v := squeeze_zero (fun n => (j n).1) (fun n => (j n).2.le) (tick_limit h)
  exact (d.comp (tendsto_id.prodMk v)).congr fun n => (k n).symm

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.shifted_limit
