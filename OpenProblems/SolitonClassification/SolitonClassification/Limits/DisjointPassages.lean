import SolitonClassification.Limits.PassageFormula

/-! # Quantitative separation of distinct traversal centers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

omit a in
theorem inside (h : c∈centers Y W) : leftEnd W c<c ∧ c<rightEnd W c := by
  unfold leftEnd rightEnd
  exact ⟨sub_lt_self _ (positive h),lt_add_of_pos_right _ (positive h)⟩

omit a in
theorem amp (h : c∈centers Y W) : 0<amplitude W c := mul_pos γ_pos (positive h)

theorem end_size (h : c∈centers Y W) :
    ‖Y (leftEnd W c)‖=amplitude W c ∧ ‖Y (rightEnd W c)‖=amplitude W c := by
  rw [(a.endpoints h).1,(a.endpoints h).2.1,norm_neg,norm_mul,axis_unit h.2,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp h)]
  exact ⟨rfl,rfl⟩

theorem ordered (h : c∈centers Y W) (k : d∈centers Y W) (l : c<d) :
    rightEnd W c≤leftEnd W d := by
  by_contra! m
  have i := inside h
  have j := inside k
  have u : max (leftEnd W c) (leftEnd W d)<min (rightEnd W c) (rightEnd W d) :=
    max_lt (lt_min (i.1.trans i.2) (i.1.trans (l.trans j.2))) (lt_min m (j.1.trans j.2))
  obtain ⟨s,r,t⟩ := nonempty_Ioo.mpr u
  have b : s∈spanAt W c := by
    rw [(a.passage h).1];exact ⟨(max_lt_iff.mp r).1,(lt_min_iff.mp t).1⟩
  have w : s∈spanAt W d := by
    rw [(a.passage k).1];exact ⟨(max_lt_iff.mp r).2,(lt_min_iff.mp t).2⟩
  have e : spanAt W c=spanAt W d := (connectedComponentIn_eq b).trans (connectedComponentIn_eq w).symm
  exact l.ne (a.unique h k (e.symm ▸ start k.2)).symm

theorem separate (h : c∈centers Y W) (k : d∈centers Y W) (l : c≠d) :
    halfSpan W c+halfSpan W d ≤ dist c d := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne l with i|i
  · have q := a.ordered h k i
    unfold rightEnd leftEnd at q
    linarith [neg_le_abs (c-d)]
  have q := a.ordered k h i
  unfold rightEnd leftEnd at q
  linarith [le_abs_self (c-d)]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.end_size
#print axioms ClosedSimilarity.Limits.Chain.ordered
#print axioms ClosedSimilarity.Limits.Chain.separate
