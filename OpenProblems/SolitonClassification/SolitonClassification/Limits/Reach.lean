import SolitonClassification.Limits.Alternation

/-! # A continuous radius for the diameter chain -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- Radius of a traversal, interpolated by the distance to the origin
on stress-free parts of the curve. -/
def reach (Y W : ℝ → ℂ) (t : ℝ) := √(total Y W t)

theorem reach_zero {Y W : ℝ → ℂ} {t : ℝ} (h : W t=0) :
    reach Y W t=‖Y t‖ := by
  rw [reach,total,h,norm_zero,mul_zero,add_zero,Real.sqrt_sq (norm_nonneg _)]

theorem reach_sq (Y W : ℝ → ℂ) (t : ℝ) : reach Y W t^2=total Y W t := by
  rw [reach,Real.sq_sqrt]
  unfold total
  have := γ_pos;positivity

theorem reach_zero_iff (Y W : ℝ → ℂ) (t : ℝ) :
    reach Y W t=0 ↔ Y t=0 ∧ W t=0 := by
  constructor
  · intro g
    have u := reach_sq Y W t
    rw [g,total,zero_pow (by decide : (2:ℕ)≠0)] at u
    have w : W t=0 := by
      by_contra k
      linarith [sq_nonneg ‖Y t‖,mul_pos γ_pos (norm_pos_iff.mpr k)]
    exact ⟨norm_eq_zero.mp ((reach_zero w).symm.trans g),w⟩
  rintro ⟨v,w⟩
  rw [reach_zero w,v,norm_zero]

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

omit a in
theorem reach_center (h : c∈centers Y W) : reach Y W c=amplitude W c := by
  have v : amplitude W c=D*radius W c := by
    rw [amplitude,halfSpan,D,←freq]
    field_simp [omega0_pos]
  apply (sq_eq_sq₀ (show 0 ≤ reach Y W c from Real.sqrt_nonneg _) (amp h).le).mp
  rw [reach_sq,total,h.1,norm_zero,v,mul_pow,radius_sq,D_sq];ring

theorem reach_eq (h : c∈centers Y W) (i : s∈Icc (leftEnd W c) (rightEnd W c)) :
    reach Y W s=amplitude W c := by
  rcases i.1.eq_or_lt with l|l
  · rw [←l,reach_zero (a.endpoints h).2.2.1,(a.end_size h).1]
  rcases i.2.eq_or_lt with r|r
  · rw [r,reach_zero (a.endpoints h).2.2.2,(a.end_size h).2]
  have m : s∈spanAt W c := by rw [(a.passage h).1]; exact ⟨l,r⟩
  exact (congrArg Real.sqrt (a.energy h.2 m)).trans (reach_center h)

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.reach_zero_iff
#print axioms ClosedSimilarity.Limits.Chain.reach_eq
