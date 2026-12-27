module

public import SolitonClassification.Rotating.ConcreteDensity
public import SolitonClassification.Branch.BranchAnnulus

@[expose] public section

/-! # Annular image closures on the certified branch -/

noncomputable section
open Set
namespace SolitonClassification.Rotating.Branch

theorem certified_annulus :
    ∃ c, Chart c ∧ ∀ t∈shifts,(¬∃ u : ℚ,rational t u) →
      ∃ r R : ℝ,0≤r ∧ r<R ∧ closure (range (curve (state (c t))))={z | ‖z‖∈Icc r R} := by
  obtain ⟨c,h⟩ := certified_chart
  exact ⟨c,h,fun _ i => (h.member _ i).annulus⟩

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.certified_annulus
