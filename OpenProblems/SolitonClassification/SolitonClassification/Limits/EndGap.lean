import SolitonClassification.Limits.Interfaces

/-! # Exact duration of initial and terminal radial legs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem distance_between_zeros (l : s≤t) (p : W s=0) (q : W t=0)
    (y : ∀ x∈Ioo s t, Y x≠0) : |‖Y t‖-‖Y s‖|=t-s :=
  (a.radial_bridge l (fun _ i => a.gap_zero p q y (Ioo_subset_Icc_self i))
    (fun _ i => norm_pos_iff.mpr (y _ i))).1

theorem final_gap (h : c∈centers Y W) (u : s∈residual Y W) (l : c<s)
    (m : ∀ x∈Ioo c s, Y x≠0) :
    rightEnd W c<s ∧ s-rightEnd W c=amplitude W c := by
  have i := inside h
  have e : rightEnd W c≤s := by
    by_contra! j
    have b : s∈spanAt W c := by rw [(a.passage h).1];exact ⟨i.1.trans l,j⟩
    exact (norm_pos_iff.mp (active b)) u.2
  have k := a.distance_between_zeros e (a.endpoints h).2.2.2 u.2
    (fun _ hx => m _ ⟨i.2.trans hx.1,hx.2⟩)
  rw [u.1,norm_zero,zero_sub,abs_neg,(a.end_size h).2,abs_of_pos (amp h)] at k
  exact ⟨by linarith [amp h],k.symm⟩

theorem first_gap (h : c∈centers Y W) (u : s∈residual Y W) (l : s<c)
    (m : ∀ x∈Ioo s c, Y x≠0) :
    s<leftEnd W c ∧ leftEnd W c-s=amplitude W c := by
  have i := inside h
  have e : s≤leftEnd W c := by
    by_contra! j
    have b : s∈spanAt W c := by rw [(a.passage h).1];exact ⟨j,l.trans i.2⟩
    exact (norm_pos_iff.mp (active b)) u.2
  have k := a.distance_between_zeros e u.2 (a.endpoints h).2.2.1
    (fun _ hx => m _ ⟨hx.1,hx.2.trans i.1⟩)
  rw [u.1,norm_zero,sub_zero,(a.end_size h).1,abs_of_pos (amp h)] at k
  exact ⟨by linarith [amp h],k.symm⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.distance_between_zeros
#print axioms ClosedSimilarity.Limits.Chain.final_gap
#print axioms ClosedSimilarity.Limits.Chain.first_gap
