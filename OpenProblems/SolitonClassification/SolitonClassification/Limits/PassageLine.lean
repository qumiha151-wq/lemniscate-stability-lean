import SolitonClassification.Limits.LocallyFinite

/-! # The unoriented line of a passage, including its endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- A unit complex number encodes a line through zero by its doubled angle. -/
def line (v : ℂ) := v/conj v
def bearing (Y W : ℝ → ℂ) (t : ℝ) :=
  if W t=0 then line (Y t) else line (W t)

theorem on_line (v : ℂ) : v=line v*conj v := by
  by_cases h : v=0
  · simp [h]
  exact (div_mul_cancel₀ v (by simpa using h : conj v ≠ 0)).symm

theorem line_scalar {z v : ℂ} {r : ℝ} (j : z≠0) (e : z=(r:ℂ)*v) :
    line z=line v := by
  have u : (r:ℂ)≠0 := (mul_ne_zero_iff.mp (e ▸ j : (r:ℂ)*v≠0)).1
  rw [e,line,line,map_mul,Complex.conj_ofReal,mul_div_mul_left _ _ u]

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem passage_line (h : c∈centers Y W)
    (i : s∈Icc (leftEnd W c) (rightEnd W c)) :
    bearing Y W s=line (axis W c) := by
  obtain ⟨u,w⟩ := (a.passage h).2 s i
  unfold bearing
  split_ifs with k
  · apply line_scalar _ u
    intro j
    exact (amp h).ne' ((a.reach_eq h i).symm.trans ((reach_zero_iff Y W s).mpr ⟨j,k⟩))
  exact line_scalar k w

theorem aligned (t : ℝ) :
    Y t=bearing Y W t*conj (Y t) ∧ W t=bearing Y W t*conj (W t) := by
  by_cases i : W t=0
  · rw [bearing,if_pos i]
    exact ⟨on_line _,by simp [i]⟩
  obtain ⟨c,h,m⟩ := a.contains (norm_pos_iff.mpr i)
  rw [(a.passage h).1] at m
  have b := Ioo_subset_Icc_self m
  refine ⟨?_,by rw [bearing,if_neg i];exact on_line _⟩
  by_cases j : Y t=0
  · simp [j]
  rw [a.passage_line h b,←line_scalar j ((a.passage h).2 t b).1]
  exact on_line _

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.line_scalar
#print axioms ClosedSimilarity.Limits.Chain.passage_line
#print axioms ClosedSimilarity.Limits.Chain.aligned
