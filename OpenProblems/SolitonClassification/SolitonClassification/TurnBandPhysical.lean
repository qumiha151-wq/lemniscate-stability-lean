import SolitonClassification.TurnBandGeometry

noncomputable section
open Set Real
namespace ClosedSimilarity.ClosedUnitFrenetCurve

/-- The comparison band for a physical arclength-parametrized profile.
The center and the positive dilation coefficient need no normalization. -/
theorem centered_angle_and_frequency (C : ClosedUnitFrenetCurve) {a x₀ y₀ l : ℝ}
    (shape : ∀ s, C.positionForce s =
      -a * (-(C.x s - x₀) * C.ty s + (C.y s - y₀) * C.tx s))
    (kl : C.positionCurvature l = 0) (xl : C.x l = x₀) (yl : C.y l = y₀)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π) :
    let T := ∫ s in l..l+C.period/2,|C.positionCurvature s|
    4.32 < T ∧ T < 4.85 ∧
    5/12 ≤ (π/T)^2 ∧ (π/T)^2 ≤ 53/100 ∧
    -(1/2) ≤ (T/π)^2 - 9/4 ∧ (T/π)^2 - 9/4 ≤ 3/20 ∧ 9/10 < |sin T| := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a*u.normalSupport s - 0*u.tangentSupport s := by
    intro s
    rw [ef,zero_mul,sub_zero]
    exact shape s
  let z := u.centeredSupportProfile law
  have pl : z.p l = 0 := by
    change -(C.x l-x₀)*C.ty l + (C.y l-y₀)*C.tx l = 0
    simp [xl,yl]
  have ql : z.q l = 0 := by
    change (C.x l-x₀)*C.tx l + (C.y l-y₀)*C.ty l = 0
    simp [xl,yl]
  rw [C.positionCurvature_eq] at kl energy ⊢
  exact z.centered_turn_band C.period_pos kl pl ql energy

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.centered_angle_and_frequency
