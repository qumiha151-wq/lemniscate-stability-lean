import LengthGrowth.ActualFlow.NashSliceSign

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- The strictly inward arclength rate transfers to a derivative estimate
for the energy–length product of the parametrized flow. -/
theorem nash_product_rate {s : ℝ} (hs : 0 ≤ s)
    (turning : let p := (c.regularPositionAt hs).closedFrenetCurve
      (∫ x in 0..p.period, p.curvature x) = 2*Real.pi ∨
      (∫ x in 0..p.period, p.curvature x) = -(2*Real.pi))
    (above : 4*Real.pi^2 < 2*c.normalizedProduct s)
    (below : 2*c.normalizedProduct s ≤ (57069/5000)*Real.pi^2) :
    c.energy s*c.lengthRate s < c.length s*c.dissipation s := by
  let g := c.regularPositionAt hs
  let p := g.closedFrenetCurve
  have e : p.energy=c.energy s := g.closedFrenetCurve_energy
  have d : p.dissipation=c.dissipation s := g.closedFrenetCurve_dissipation
  have l : p.period=c.length s := rfl
  have j : (∫ x in 0..p.period,p.curvature x*p.force x)=c.lengthRate s :=
    g.arclength_integral_curvature_force
  have u : 2*p.energy*p.period=2*c.normalizedProduct s := by
    rw [e,l,normalizedProduct]; ring
  have sign : p.energy*(∫ x in 0..p.period,p.curvature x*p.force x)<p.period*p.dissipation := by
    rcases turning with positive | negative
    · exact p.nash_bending_one_turn_strict positive (u ▸ above) (u ▸ below)
    · exact p.nash_bending_negative_turn_strict negative (u ▸ above) (u ▸ below)
  rwa [e,j,l,d] at sign

/-- At a fixed level it suffices to identify the turning on boundary slices. -/
theorem nash_product_barrier (hf : c.IsNormalFEF) {C : ℝ}
    (above : 4*Real.pi^2 < C) (below : C ≤ (57069/5000)*Real.pi^2)
    (initial : 2*c.normalizedProduct 0 ≤ C)
    (turning : ∀ s (hs : 0 ≤ s), 2*c.normalizedProduct s = C →
      let p := (c.regularPositionAt hs).closedFrenetCurve
      (∫ x in 0..p.period,p.curvature x) = 2*Real.pi ∨
      (∫ x in 0..p.period,p.curvature x) = -(2*Real.pi)) :
    ∀ t, 0 ≤ t → 2*c.normalizedProduct t ≤ C := by
  intro t ht
  apply LengthGrowth.DefectFour.sublevel_forward ht
    (continuousOn_const.mul c.normalizedProduct_continuousOn) initial
  intro s hs eq
  change 2*c.normalizedProduct s = C at eq
  have sign := c.nash_product_rate hs (turning s hs eq) (by rwa [eq]) (by rwa [eq])
  refine ⟨2*(c.energy s*c.lengthRate s-c.length s*c.dissipation s), by linarith, ?_⟩
  exact (c.normalizedProduct_right_derivative hf hs).const_mul 2

/-- With arbitrary initial turning, a bound on the initial geometry alone
implies the fourth-root length estimate for the full forward flow. -/
theorem quarter_length_of_initial_nash (hf : c.IsNormalFEF)
    (initial : 2*c.normalizedProduct 0 < Real.pi^4) : c.HasQuarterLengthBound := by
  have big : 4*Real.pi^2 < Real.pi^4 := by
    have sq : 4<Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
    nlinarith only [mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr sq)]
  let B := max (2*c.normalizedProduct 0) (4*Real.pi^2)
  let C := (B+Real.pi^4)/2
  have low : B<Real.pi^4 := max_lt initial big
  have start : 2*c.normalizedProduct 0≤B := le_max_left _ _
  have floor : 4*Real.pi^2≤B := le_max_right _ _
  have bc : B<C := by dsimp only [C]; linarith
  have top : C<Real.pi^4 := by dsimp only [C]; linarith
  have pi2 : Real.pi^2<(57069/5000:ℝ) := by
    nlinarith only [mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0<3.15+Real.pi by positivity)]
  have upper : C≤(57069/5000)*Real.pi^2 := by
    nlinarith only [top,mul_le_mul_of_nonneg_right pi2.le (sq_nonneg Real.pi)]
  have bound := c.nash_product_barrier hf (floor.trans_lt bc) upper (start.trans bc.le) (by
    intro s hs eq
    let g := c.regularPositionAt hs
    apply g.closedFrenetCurve.nash_below_pi_fourth_turning
    rw [g.closedFrenetCurve_energy]
    change 2*c.energy s*c.length s<Real.pi^4
    change 2*(c.energy s*c.length s)=C at eq
    linarith only [eq,top])
  apply c.quarter_length_of_bounded_absoluteCurvature hf
  apply c.bounded_absoluteCurvature_of_bounded_energyLength
  refine ⟨C/2,fun t ht => ?_⟩
  change c.normalizedProduct t ≤ _
  linarith only [bound t ht]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_nash
