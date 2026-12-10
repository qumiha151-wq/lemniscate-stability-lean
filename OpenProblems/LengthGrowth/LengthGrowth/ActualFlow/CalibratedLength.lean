import LengthGrowth.ActualFlow.CalibratedTurning
import LengthGrowth.ActualFlow.NashInitialTurn

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.ForwardImmersion

/-- The initial bending bound alone forces the initial signed turning to
have absolute value one. The one-turn flow estimate then applies. -/
theorem bending_sublevel_112_invariant (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (initial : 2*c.normalizedProduct 0 ≤ 112) :
    ∀ t, 0 ≤ t → 2*c.normalizedProduct t ≤ 112 := by
  let g := c.regularPositionAt (t:=0) (by rfl)
  have init : 2*g.closedFrenetCurve.energy*g.closedFrenetCurve.period ≤ 112 := by
    rw [g.closedFrenetCurve_energy]
    change 2*c.energy 0*c.length 0 ≤ 112
    change 2*(c.energy 0*c.length 0) ≤ 112 at initial
    linarith only [initial]
  have tr := g.closedFrenetCurve.bending_at_most_112_turning init
  rw [g.nash_closed_turn_eq_material] at tr
  have sq : (157/50:ℝ)^2<Real.pi^2 := by
    nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-157/50)]
  have cap : (112:ℝ) ≤ (57069/5000)*Real.pi^2 := by linarith only [sq]
  have gap : 4*Real.pi^2 < 112 := by
    nlinarith only [mul_pos (sub_pos.mpr Real.pi_lt_four) (show 0<4+Real.pi by positivity)]
  apply c.nash_product_barrier hf gap cap initial
  intro s hs _
  dsimp only
  rw [c.nash_closed_turn_at hf hs]
  exact tr

theorem quarter_length_of_initial_bending_le_112 (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (initial : 2*c.normalizedProduct 0 ≤ 112) : c.HasQuarterLengthBound := by
  have bound := c.bending_sublevel_112_invariant hf initial
  apply c.quarter_length_of_bounded_absoluteCurvature hf
  apply c.bounded_absoluteCurvature_of_bounded_energyLength
  refine ⟨56,fun t ht => ?_⟩
  change c.normalizedProduct t ≤ 56
  linarith only [bound t ht]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.bending_sublevel_112_invariant
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_bending_le_112
