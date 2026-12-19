import SolitonClassification.Limits.OriginContacts

/-! # Variation as a convergent sum, allowing an arbitrary closed residual set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem radial_partition (p : Y s=0) (q : Y t=0) :
    Ioc s t ∩ radialTimes Y W =
      ⋃ g : gaps Y s t, Ioo g.val.1 g.val.2 ∩ radialTimes Y W := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro i
    obtain ⟨g,h⟩ := gap_exists a.yc p q (Ioc_subset_Icc_self i.1) i.2.2
    exact ⟨g,h,i.2⟩
  rintro ⟨g,b,r⟩
  exact ⟨⟨g.2.1.trans_lt b.1,b.2.le.trans g.2.2.1⟩,r⟩

theorem variation_sum (l : s≤t) (p : Y s=0) (q : Y t=0) :
    HasSum (fun g : gaps Y s t => D * |radius W g.val.2-radius W g.val.1|)
      (variationOnFromTo (reach Y W) univ s t) := by
  let : Countable (gaps Y s t) := (gaps_countable Y s t).to_subtype
  let F (g : gaps Y s t) := Ioo g.val.1 g.val.2 ∩ radialTimes Y W
  have k : IntegrableOn (fun _ => (1:ℝ)) (⋃ g, F g) volume := by
    unfold F
    rw [←a.radial_partition p q]
    exact continuous_const.integrableOn_Ioc.mono_set inter_subset_left
  have v : Pairwise (fun g h => Disjoint (F g) (F h)) := by
    intro g h i
    exact ((gaps_disjoint Y s t) g.2 h.2
      (fun e => i (Subtype.ext e))).mono inter_subset_left inter_subset_left
  have j := hasSum_integral_iUnion (s:=F)
    (fun g => measurableSet_Ioo.inter a.radial_measurable) v k
  simp only [setIntegral_const,smul_eq_mul,mul_one,F] at j
  rw [a.variation_time l,a.radial_partition p q]
  apply j.congr_fun
  intro g
  symm
  exact a.gap_time g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2

theorem variation_all (l : s≤t) (p : Y s=0) (q : Y t=0) :
    Summable (fun g : gaps Y s t => |radius W g.val.2-radius W g.val.1|) ∧
    variationOnFromTo (reach Y W) univ s t =
      D*∑' g : gaps Y s t, |radius W g.val.2-radius W g.val.1| := by
  have h := a.variation_sum l p q
  exact ⟨(summable_mul_left_iff D_pos.ne').mp h.summable,by rw [←h.tsum_eq,tsum_mul_left]⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.variation_sum
#print axioms ClosedSimilarity.Limits.Chain.variation_all
