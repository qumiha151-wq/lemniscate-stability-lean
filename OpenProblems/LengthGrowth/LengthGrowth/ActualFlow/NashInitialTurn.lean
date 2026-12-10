import LengthGrowth.ActualFlow.NashLengthBarrier
import LengthGrowth.ActualFlow.NashTurningConservation

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- Either sign of initial turning is allowed. Both the energy assumption
and the turning assumption refer to the given initial immersion. -/
theorem quarter_length_of_initial_nash_one_turn (hf : c.IsNormalFEF)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi ∨
      arcTurn (c.position 0) 0 c.period = -(2*Real.pi))
    (initial : 2*c.normalizedProduct 0 ≤ (57069/5000)*Real.pi^2) :
    (∀ t, 0 ≤ t → 2*c.normalizedProduct t ≤ (57069/5000)*Real.pi^2) ∧
      c.HasQuarterLengthBound := by
  have gap : 4*Real.pi^2 < (57069/5000:ℝ)*Real.pi^2 := by
    nlinarith only [sq_pos_of_pos Real.pi_pos]
  have bound := c.nash_product_barrier hf gap le_rfl initial (by
    intro s hs _
    dsimp only
    rw [c.nash_closed_turn_at hf hs]
    exact turn)
  refine ⟨bound,?_⟩
  apply c.quarter_length_of_bounded_absoluteCurvature hf
  apply c.bounded_absoluteCurvature_of_bounded_energyLength
  refine ⟨((57069/5000)*Real.pi^2)/2, fun t ht => ?_⟩
  change c.normalizedProduct t ≤ _
  linarith only [bound t ht]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_nash_one_turn
