import SolitonClassification.Limits.Reach

/-! # Sharp modulus of the radius across arbitrary combinations of passages -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem ends_inside (l : s≤t) (e : reach Y W s≠reach Y W t) :
    (∃ x∈Icc s t, reach Y W s=‖Y x‖) ∧ (∃ y∈Icc s t, reach Y W t=‖Y y‖) := by
  constructor
  · by_cases i : W s=0
    · exact ⟨s,left_mem_Icc.mpr l,reach_zero i⟩
    obtain ⟨c,h,m⟩ := a.contains (norm_pos_iff.mpr i)
    rw [(a.passage h).1] at m
    have r := a.reach_eq h (Ioo_subset_Icc_self m)
    refine ⟨rightEnd W c,⟨m.2.le,?_⟩,r.trans (a.end_size h).2.symm⟩
    by_contra! f
    exact e (r.trans (a.reach_eq h ⟨m.1.le.trans l,f.le⟩).symm)
  · by_cases i : W t=0
    · exact ⟨t,right_mem_Icc.mpr l,reach_zero i⟩
    obtain ⟨c,h,m⟩ := a.contains (norm_pos_iff.mpr i)
    rw [(a.passage h).1] at m
    have r := a.reach_eq h (Ioo_subset_Icc_self m)
    refine ⟨leftEnd W c,⟨?_,m.1.le⟩,r.trans (a.end_size h).1.symm⟩
    by_contra! f
    exact e ((a.reach_eq h ⟨f.le,l.trans m.2.le⟩).trans r.symm)

theorem reach_bound (l : s≤t) : |reach Y W s-reach Y W t|≤t-s := by
  by_cases e : reach Y W s=reach Y W t
  · rw [e,sub_self,abs_zero];exact sub_nonneg.mpr l
  obtain ⟨⟨x,i,h⟩,y,j,k⟩ := a.ends_inside l e
  rw [h,k]
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [←dist_eq_norm_sub]
  apply (a.chord x y).trans
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [i.1,i.2,j.1,j.2]

theorem reach_lipschitz : LipschitzWith 1 (reach Y W) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq]
  rcases le_total s t with i|i
  · rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr i)]
    exact a.reach_bound i
  rw [abs_sub_comm (reach Y W s),abs_of_nonneg (sub_nonneg.mpr i)]
  exact a.reach_bound i

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.ends_inside
#print axioms ClosedSimilarity.Limits.Chain.reach_lipschitz
