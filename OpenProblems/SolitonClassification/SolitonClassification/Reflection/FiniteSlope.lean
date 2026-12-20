import SolitonClassification.Reflection.NormalizedSlope

/-! # Strict decrease of the normalized slope at finite index on any compact interval -/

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

theorem tilt_d {t : ℝ} (i : 0<t) :
    HasDerivAt tilt (2*slope*variableRate t) t :=
  (((variable_d i).const_mul (2*slope)).add_const slope).sub_const offset

theorem tilt_negative {t : ℝ} (i : t∈Ioo (0:ℝ) 1) : deriv tilt t<0 := by
  rw [(tilt_d i.1).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos slope_pos) (rate_negative i)

theorem tilt_anti : StrictAntiOn tilt (Ioo (0:ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun _ w => (tilt_d w.1).continuousAt.continuousWithinAt)
    (fun _ h => tilt_negative (interior_subset h))

theorem derivative_negative {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∀ᶠ u in near a, deriv (slopeAt u.1) u.2<0 :=
  (slope_series i).diff.together.eventually (gt_mem_nhds (tilt_negative i))

theorem slope_smooth {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∀ᶠ u in near a, ContDiffAt ℝ ∞ (slopeAt u.1) u.2 := by
  obtain ⟨F,h,k⟩ := slope_series i
  filter_upwards [localize (W:=fun j t => slopeAt j t=F t j) k,tendsto_snd.eventually h]
    with u v y
  exact ((ContinuousMap.evalCLM ℝ (u.1:Index) (M:=ℝ)).contDiff.contDiffAt.comp _
    y.1).congr_of_eventuallyEq v

theorem decreasing {l r : ℝ} (p : 0<l) (b : r<1) :
    ∀ᶠ j in atTop, StrictAntiOn (slopeAt j) (Icc l r) ∧
      ∀ t∈Icc l r, ContDiffAt ℝ ∞ (slopeAt j) t ∧ deriv (slopeAt j) t<0 := by
  have w : ∀ᶠ j in atTop, ∀ t∈Icc l r,
      ContDiffAt ℝ ∞ (slopeAt j) t ∧ deriv (slopeAt j) t<0 := by
    apply compact_tail isCompact_Icc
    intro t h
    have i := Icc_subset_Ioo p b h
    exact (slope_smooth i).and (derivative_negative i)
  filter_upwards [w] with j h
  exact ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ u =>
    (h _ u).1.continuousAt.continuousWithinAt) (fun _ i => (h _ (interior_subset i)).2),h⟩

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.decreasing
