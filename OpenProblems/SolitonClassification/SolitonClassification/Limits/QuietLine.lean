import SolitonClassification.Limits.PassageLine

/-! # Between two stress zeros away from the center the entire interval is radial -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem gap_zero (p : W s=0) (q : W t=0)
    (y : ∀ x∈Ioo s t, Y x≠0) (i : d∈Icc s t) : W d=0 := by
  by_contra j
  obtain ⟨c,h,b⟩ := a.contains (norm_pos_iff.mpr j)
  have k := ((a.passage h).1 ▸ b : d∈Ioo (leftEnd W c) (rightEnd W c))
  refine y c ⟨?_,?_⟩ h.1
  · by_contra! l
    have u : s∈spanAt W c := by
      rw [(a.passage h).1]
      exact ⟨(inside h).1.trans_le l,i.1.trans_lt k.2⟩
    exact (norm_pos_iff.mp (active u)) p
  · by_contra! l
    have u : t∈spanAt W c := by
      rw [(a.passage h).1]
      exact ⟨k.1.trans_le i.2,l.trans_lt (inside h).2⟩
    exact (norm_pos_iff.mp (active u)) q

theorem gap_line (l : s≤t) (p : W s=0) (q : W t=0)
    (y : ∀ x∈Icc s t, Y x≠0) : bearing Y W s=bearing Y W t := by
  obtain ⟨_,v,_,f⟩ := a.radial_bridge l
    (fun _ i => a.gap_zero p q (fun x hx => y x (Ioo_subset_Icc_self hx)) (Ioo_subset_Icc_self i))
    (fun x i => norm_pos_iff.mpr (y x (Ioo_subset_Icc_self i)))
  have u := left_mem_Icc.mpr l
  have w := right_mem_Icc.mpr l
  rw [bearing,bearing,if_pos p,if_pos q,line_scalar (y s u) (f s u),
    line_scalar (y t w) (f t w)]

theorem interval_line (l : s≤t) (p : W s=0 ∨ W t=0)
    (y : ∀ x∈Icc s t, Y x≠0) : bearing Y W s=bearing Y W t := by
  rcases p with p|q
  · by_cases q : W t=0
    · exact a.gap_line l p q y
    obtain ⟨c,h,b⟩ := a.contains (norm_pos_iff.mpr q)
    rw [(a.passage h).1] at b
    have e : s≤leftEnd W c := by
      by_contra! k
      have u : s∈spanAt W c := by rw [(a.passage h).1]; exact ⟨k,l.trans_lt b.2⟩
      exact (norm_pos_iff.mp (active u)) p
    have i := ((inside h).1.trans (inside h).2).le
    rw [a.gap_line e p (a.endpoints h).2.2.1 (fun _ r => y _ ⟨r.1,r.2.trans b.1.le⟩),
      a.passage_line h (left_mem_Icc.mpr i),a.passage_line h (Ioo_subset_Icc_self b)]
  by_cases p : W s=0
  · exact a.gap_line l p q y
  obtain ⟨c,h,b⟩ := a.contains (norm_pos_iff.mpr p)
  rw [(a.passage h).1] at b
  have e : rightEnd W c≤t := by
    by_contra! k
    have u : t∈spanAt W c := by rw [(a.passage h).1];exact ⟨b.1.trans_le l,k⟩
    exact (norm_pos_iff.mp (active u)) q
  have i := ((inside h).1.trans (inside h).2).le
  rw [←a.gap_line e (a.endpoints h).2.2.2 q (fun _ r => y _ ⟨b.2.le.trans r.1,r.2⟩),
    a.passage_line h (right_mem_Icc.mpr i),a.passage_line h (Ioo_subset_Icc_self b)]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.gap_zero
#print axioms ClosedSimilarity.Limits.Chain.gap_line
#print axioms ClosedSimilarity.Limits.Chain.interval_line
