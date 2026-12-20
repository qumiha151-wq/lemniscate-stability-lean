import SolitonClassification.Reflection.CompactPictures

/-! # Hausdorff convergence over entire first closed periods -/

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

namespace Rings
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem full_annulus (h : Tendsto N atTop atTop) :
    Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (annulus a)) atTop (𝓝 0) := by
  have k := ((tendsto_const_nhds (x:=π)).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h)).mul_const D
  rw [zero_mul] at k
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have u := _root_.half_pos i
  filter_upwards [relation s,s.rational,Metric.tendstoUniformlyOn_iff.mp (quadrant s) _ u,
    k.eventually (gt_mem_nhds u)] with j e c w v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg]
  apply (comparison s.ratio e c u w).trans_lt
  change π/(N j:ℝ)*D<ε/2 at v
  linarith only [v]

theorem full_ellipse (h : ∀ᶠ j in atTop, (P j).turn=π) :
    Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (range (Oval.ellipse a)))
      atTop (𝓝 0) := by
  rw [←trace_image s.ratio.1]
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have u := _root_.half_pos i
  filter_upwards [Metric.tendstoUniformly_iff.mp (exact_fit s h) _ u] with j v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg,picture,
    drawing_range (P j)]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist u.le ?_ ?_) (half_lt_self i)
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(dist_comm _ _).trans_le (v x).le⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,(v x).le⟩

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.full_annulus
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.full_ellipse
