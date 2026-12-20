import SolitonClassification.Reflection.PositiveCurvature

/-! # The actual normalized angle has a unique nondegenerate minimum on any interval straddling the fold -/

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

namespace Fold
open Series

variable {l r : ℝ} (p : 0<l) (b : r<1)
include p b

theorem normalized {u : ℕ → ℝ} (i : center∈Ioo l r)
    (v : Tendsto u atTop (𝓝 center)) (z : ∀ᶠ j in atTop, slopeAt j (u j)=0) :
    ∀ᶠ j in atTop, Valley (Series.scaled j) l r (u j) := by
  filter_upwards [v.eventually (isOpen_Ioo.mem_nhds i),z,decreasing p b,
    (on_interval p b).physical] with j k y s h
  have m := Ioo_subset_Icc_self k
  have q := Icc_subset_Ioo p b m
  refine ⟨k,fun t a => (h t a).1.reading.continuousAt.continuousWithinAt,?_,
    second_pos q y (s.2 _ m).2,fun t a e => ?_,fun t a e => ?_⟩
  · rw [slope_formula q,y,mul_zero]
  · have w := Icc_subset_Ioo p b a
    rw [slope_formula w]
    exact mul_neg_of_neg_of_pos (negative w) (y ▸ s.1 a m e)
  have w := Icc_subset_Ioo p b a
  rw [slope_formula w]
  exact mul_pos_of_neg_of_neg (negative w) (y ▸ s.1 m a e)

omit p b in
theorem critical_values {u : ℕ → ℝ} (v : Tendsto u atTop (𝓝 center)) :
    Tendsto (fun j => Series.scaled j (u j)) atTop (𝓝 bottom) := by
  rw [←bottom_eq]
  have w : Tendsto (fun j => (j,u j)) atTop (near center) := tendsto_id.prodMk v
  simpa only [Function.comp_def] using! (series center_bounds).2.2.together.comp w

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.normalized
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.critical_values
