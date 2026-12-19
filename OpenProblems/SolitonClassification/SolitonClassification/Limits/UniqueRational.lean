import SolitonClassification.Limits.CycleAngle

/-! # Existence and signed uniqueness for every sufficiently small reduced rational turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem unique_rational (B : ℝ) :
    ∃ R δ : ℝ, B≤R ∧ 0<δ ∧
    ∀ (t : ℝ) (n : ℕ) (m : ℤ), t≠0 → |t|<δ → 0<n → IsCoprime (n:ℤ) m →
      n*t=m*(2*π) →
        ∃ p : Profile, R<p.H ∧ RealCycle p n m ∧ Returns p t ∧
          ∀ p' : Profile, R≤p'.H → Returns p' t → p.H=p'.H ∧ SameCurve p p' := by
  obtain ⟨C,w⟩ := angle_rigidity
  obtain ⟨D,i⟩ := short_reversal
  let R := max B (max C D)
  obtain ⟨δ,d,k⟩ := rational_returns R
  refine ⟨R,δ,le_max_left _ _,d,fun t n m a b v j l => ?_⟩
  obtain ⟨p,x,y⟩ := k t a b n m v j l
  have h := le_of_max_le_right x.le
  obtain ⟨g⟩ := (i p (le_of_max_le_right h) y.two).1
  have e := y.returns l v g
  exact ⟨p,x,y,e,fun p' u f => (w p p' (le_of_max_le_left h)
    (le_of_max_le_left (le_of_max_le_right u)) t e f).2⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.unique_rational
