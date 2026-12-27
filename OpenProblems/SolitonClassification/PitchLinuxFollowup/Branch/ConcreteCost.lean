module

public import SolitonClassification.Rotating.ConcreteDensity
public import SolitonClassification.Branch.BranchCost

@[expose] public section

/-! # Closure and the energy cap on the same certified pitch branch -/

noncomputable section
open Filter Real
namespace SolitonClassification.Rotating.Branch

theorem certified_cost :
    ∃ c, Chart c ∧
    (∀ t∈shifts,(∃ L,0<L ∧ closesAt (state (c t)) L) ↔ ∃ u : ℚ,rational t u) ∧
    (∀ t∈shifts,∀ L,0<L → closesAt (state (c t)) L →
      ∃ u : ℚ,rational t u ∧ (u.den:ℝ)/40<L ∧
        (u.den:ℝ)^2/(1600*√2)<energy (state (c t)) L*L) ∧
    (∀ B : ℝ,((fun t => c t 4) '' under c B).Finite) ∧
    ∀ (y w : ℕ → ℝ) (r : ℕ → ℚ),Function.Injective y → (∀ n,y n∈shifts) →
      (∀ n,rational (y n) (r n)) → (∀ n,0<w n ∧ closesAt (state (c (y n))) (w n)) →
      Tendsto (fun n => (r n).den) atTop atTop ∧
      Tendsto (fun n => energy (state (c (y n))) (w n)*w n) atTop atTop := by
  obtain ⟨c,h⟩ := certified_chart
  exact ⟨c,h,fun _ i => (h.member _ i).closes_iff,
    fun _ i _ => (h.member _ i).intrinsic,h.finitely_many,h.escapes⟩

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.certified_cost
