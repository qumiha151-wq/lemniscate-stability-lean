module

public import SolitonClassification.Rotating.FullCandidate
public import SolitonClassification.Branch.PitchDensity

@[expose] public section

/-! # The explicit interval, using the two original 4000-step certificates -/

noncomputable section
namespace SolitonClassification.Rotating.Branch

theorem certified_chart : ∃ c, Chart c := by
  have h := FullPathFinalInputs.final_inputs_of_two_blocks
    FullGridP.certificate FullGridM.certificate
    FullGridP.state_start FullGridP.matrix_start FullGridM.state_start FullGridM.matrix_start
    FullGridPActual.terminal_state FullGridPActual.terminal_matrix
    FullGridMActual.terminal_state FullGridMActual.terminal_matrix
  exact chart_of_enclosures h.plus h.minus Endpoint4000Finite.value h.value h.jacobian h.residual

theorem specified_interval :
    ∃ c, Chart c ∧
    (narrow c).Countable ∧
    (∀ x y,mid-halfWidth≤x → x<y → y≤mid+halfWidth → ∃ w∈narrow c,x<w ∧ w<y) ∧
    (∀ x∈realized c,0<x ∧ ∃ t∈shifts,∃ u : ℚ,rational t u ∧ x=c t 4 ∧ noncircular (c t) ∧
      closes (c t) ((u.den:ℝ)*(2*c t 2))) ∧
    (c 0 4∈realized c ∧ actualShootingMap CandidateInputs.phaseReal (c 0)=0 ∧
      ∀ p X Y,CandidateFinalAssembly.GeometricConclusion p X Y → c 0=p) ∧
    ∀ δ : ℝ,0<δ →
      (∃ x∈realized c,c 0 4-δ<x ∧ x<c 0 4) ∧ (∃ y∈realized c,c 0 4<y ∧ y<c 0 4+δ) := by
  obtain ⟨c,h⟩ := certified_chart
  exact ⟨c,h,h.narrow_dense.1,h.narrow_dense.2,fun _ i => h.actual i,h.root,h.two_sided⟩

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.certified_chart
#print axioms SolitonClassification.Rotating.Branch.specified_interval
