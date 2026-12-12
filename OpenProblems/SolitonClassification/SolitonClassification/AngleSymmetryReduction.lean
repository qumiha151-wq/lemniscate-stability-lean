import SolitonClassification.AngleSymmetryPhysical

noncomputable section
open Real Set MeasureTheory
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C : ClosedUnitFrenetCurve) {a b x₀ y₀ : ℝ} {θ : ℝ → ℝ}

/-- A reflected tangent angle after a positive shift. The constant c
allows any choice of axes and any additive offset of the angle. -/
theorem reflection_of_angle_shift {d c : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (angle : ∀ s, HasDerivAt θ (C.positionCurvature s) s)
    (hd : 0 < d) (shift : ∀ s,θ (s+d) = c-θ s) :
    b = 0 ∧ C.ReflectionShift x₀ y₀ d := by
  apply C.reflection_of_curvature_shift shape hd
  intro s
  have h : HasDerivAt (fun t => θ (t+d)) (C.positionCurvature (s+d)) s := by
    apply ((angle (s+d)).comp s ((hasDerivAt_id' s).add_const d)).congr_deriv
    ring
  simp_rw [shift] at h
  exact h.unique ((angle s).const_sub c)

/-- Applying the two symmetries to the physical curve yields a centered
pure dilation. The energy cap is used only for the final turn estimates. -/
theorem symmetric_angle_reduction {l c : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (angle : ∀ s, HasDerivAt θ (C.positionCurvature s) s)
    (shift : ∀ s,θ (s+C.period/2) = c-θ s)
    (even : ∀ s,θ (2*l-s) = θ s) :
    b = 0 ∧ C.ReflectionShift x₀ y₀ (C.period/2) ∧
    C.positionCurvature l = 0 ∧ C.x l = x₀ ∧ C.y l = y₀ ∧
    (C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π →
      let T := ∫ s in l..l+C.period/2,|C.positionCurvature s|
      4.32 < T ∧ T < 4.85 ∧ 5/12 ≤ (π/T)^2 ∧ (π/T)^2 ≤ 53/100 ∧
      -(1/2) ≤ (T/π)^2 - 9/4 ∧ (T/π)^2 - 9/4 ≤ 3/20 ∧ 9/10 < |sin T|) := by
  obtain ⟨hb,reflected⟩ := C.reflection_of_angle_shift shape angle (half_pos C.period_pos) shift
  obtain ⟨kl,xl,yl⟩ := (C.center_iff_even_angle shape angle).mpr even
  refine ⟨hb,reflected,kl,xl,yl,fun cap => ?_⟩
  simp only [hb,zero_mul,sub_zero] at shape
  exact C.centered_angle_and_frequency shape kl xl yl cap

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.symmetric_angle_reduction
