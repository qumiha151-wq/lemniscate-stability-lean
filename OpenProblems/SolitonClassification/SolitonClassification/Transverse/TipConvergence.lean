import SolitonClassification.Transverse.PositivePast

/-! # Uniqueness upgrades every cluster state to convergence of all normalized shots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem tip_converges {a : Phase} (d : LaunchData q a) :
    Tendsto (fun n => (f.p n).innerState 0) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  by_contra h
  obtain ⟨j,m,u⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let v := f.subsequence j m.tendsto_atTop
  obtain ⟨b,s,r,g⟩ := v.extract_tip
  have z := (v.subsequence s r.tendsto_atTop).launches g
  rw [z.unique d] at g
  obtain ⟨n,k⟩ := (Metric.tendsto_nhds.mp g _ e).exists
  exact u (s n) k

include f in
theorem tip_exists : ∃! a : Phase, LaunchData q a := by
  obtain ⟨a,s,r,g⟩ := f.extract_tip
  have d := (f.subsequence s r.tendsto_atTop).launches g
  exact ⟨a,d,fun _ v => v.unique d⟩

end Series

theorem unique_tip {q : ℝ} (y : 0 < q) (h : q ≤ 1/10^13) :
    ∃! a : Phase, LaunchData q a := by
  obtain ⟨_,_,⟨v⟩⟩ := series_exists y h
  exact v.tip_exists

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.tip_converges
#print axioms ClosedSimilarity.Limits.Ray.unique_tip
