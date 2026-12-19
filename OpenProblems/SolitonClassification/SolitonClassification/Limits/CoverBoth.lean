import SolitonClassification.Limits.CoverBranch

/-! # Every high-stress two-inflection return is in exactly the signed family selected by its angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem covers_both {q : ℝ} (f : Family q) (g : Family (-q)) :
    ∃ R, ∀ p : Profile, R≤p.H → ∀ t, Returns p t →
      (t*q<0 ∧ 0≤p.across 0*q ∧ f.Models p) ∨
      (0<t*q ∧ p.across 0*q≤0 ∧ g.Models p) := by
  obtain ⟨R,i⟩ := f.covers
  obtain ⟨S,j⟩ := g.covers
  refine ⟨max R S,fun p h t k => ?_⟩
  have m := (returns_iff p).mp ⟨t,k⟩
  rcases le_total 0 (p.across 0*q) with a|a
  · have v := i p (le_of_max_le_left h) m a
    exact Or.inl ⟨(f.identifies v k).1,a,v⟩
  have v := j p (le_of_max_le_right h) m (by rw [mul_neg];linarith)
  have w := (g.identifies v k).1
  rw [mul_neg] at w
  exact Or.inr ⟨by linarith,a,v⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.covers_both
