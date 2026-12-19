import SolitonClassification.Limits.CompleteSpans
import SolitonClassification.Limits.Alternation

/-! # Variation between neighboring visits to the origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def nextCenter (Y W : ℝ → ℂ) (c : ℝ) := sInf (Ioi c ∩ centers Y W)
def jump (Y W : ℝ → ℂ) (c : ℝ) := |radius W (nextCenter Y W c)-radius W c|

theorem scaled_radius (W : ℝ → ℂ) (x : ℝ) : amplitude W x = D*radius W x := by
  rw [amplitude,halfSpan,D,←freq]
  field_simp [omega0_pos]

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem visit_step (h : c∈centers Y W) (k : d∈centers Y W) (l : c<d)
    (gap : ∀ x∈Ioo c d, x∉centers Y W) (live : ∀ x∈Icc c d, 0<reach Y W x) :
    nextCenter Y W c=d ∧ axis W d= -axis W c ∧
      variationOnFromTo (reach Y W) univ c d = D*jump Y W c := by
  have e : nextCenter Y W c=d := by
    apply IsLeast.csInf_eq
    exact ⟨⟨l,k⟩,fun x i => le_of_not_gt fun j => gap x ⟨i.1,j⟩ i.2⟩
  have q (x : ℝ) (i : x∈Icc c d) (z : W x=0) : Y x≠0 :=
    (reach_pos.mp (live x i)).resolve_right (not_ne_iff.mpr z)
  obtain ⟨r,u,_⟩ := a.alternate h k l gap (fun x i => q x (Ioo_subset_Icc_self i))
  have m : (Ioc c d ∩ radialTimes Y W : Set ℝ) =ᵐ[volume] Ioc (rightEnd W c) (leftEnd W d) := by
    filter_upwards [a.interfaces_countable.ae_notMem volume] with x i
    have s : x≠rightEnd W c := fun y => i (.inr ⟨_,h,y.symm⟩)
    have t : x≠leftEnd W d := fun y => i (.inl ⟨_,k,y.symm⟩)
    refine propext ⟨fun v => ?_,fun v => ?_⟩
    · have j := (a.cut_left v.2.1 h).resolve_left ((inside h).1.trans v.1.1).not_ge
      have b := (a.cut_left v.2.1 k).resolve_right (v.1.2.trans_lt (inside k).2).not_ge
      exact ⟨j.lt_of_ne (Ne.symm s),b⟩
    have p : x∈Ioc c d := ⟨(inside h).2.trans v.1,v.2.trans (inside k).1.le⟩
    have z := a.quiet h k gap (show x∈Ioo _ _ from ⟨v.1,v.2.lt_of_ne t⟩)
    exact ⟨p,z,q x (Ioc_subset_Icc_self p) z⟩
  refine ⟨e,r,?_⟩
  rw [a.variation_time l.le,measureReal_congr m,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (a.ordered h k l)),u,jump,e,scaled_radius,
    scaled_radius,←mul_sub,abs_mul,abs_of_pos D_pos]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.visit_step
