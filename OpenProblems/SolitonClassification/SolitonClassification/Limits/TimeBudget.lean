import SolitonClassification.Limits.RadialDuration

/-! # The exact length decomposition on arbitrary finite intervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem time_split (l : s≤t) :
    t-s = volume.real (Ioc s t ∩ residual Y W) +
      volume.real (Ioc s t ∩ crossingTimes W) +
      variationOnFromTo (reach Y W) univ s t := by
  rw [a.variation_time l]
  have e : (Ioc s t ∩ residual Y W ∪ Ioc s t ∩ crossingTimes W) ∪
      Ioc s t ∩ radialTimes Y W = Ioc s t := by
    ext x
    simp only [mem_union,mem_inter_iff,radialTimes,residual,crossingTimes,mem_ofPred_eq,Ne]
    tauto
  have u : Disjoint (Ioc s t ∩ residual Y W) (Ioc s t ∩ crossingTimes W) :=
    disjoint_left.mpr fun _ i j => j.2 i.2.2
  have v : Disjoint (Ioc s t ∩ residual Y W ∪ Ioc s t ∩ crossingTimes W)
      (Ioc s t ∩ radialTimes Y W) := by
    apply disjoint_left.mpr
    rintro x (i|i) j
    · exact j.2.2 i.2.1
    exact i.2 j.2.1
  have k (S : Set ℝ) : volume (Ioc s t ∩ S) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
  have o := ne_top_of_le_ne_top measure_Ioc_lt_top.ne
    (measure_mono (union_subset (inter_subset_left (s:=Ioc s t) (t:=residual Y W))
      (inter_subset_left (t:=crossingTimes W))) (μ:=volume))
  rw [←measureReal_union u (measurableSet_Ioc.inter a.crossing_measurable) (k _) (k _),
    ←measureReal_union v (measurableSet_Ioc.inter a.radial_measurable) o (k _),e,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l)]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.time_split
