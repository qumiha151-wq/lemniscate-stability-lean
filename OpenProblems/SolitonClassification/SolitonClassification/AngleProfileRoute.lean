import SolitonClassification.AnglePhasePhysical
import SolitonClassification.AngleSymmetryReduction

noncomputable section
open Real
namespace ClosedSimilarity.ClosedUnitFrenetCurve

/-- Transport the symmetry tests on the translated angle selected by
normalized_angle back to the original curve and its phase point t. -/
theorem phase_symmetry_tests (C : ClosedUnitFrenetCurve) {a b x₀ y₀ t : ℝ} {φ : ℝ → ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (angle : ∀ s, HasDerivAt φ (C.positionCurvature (s+t)) s) :
    ((∀ s,φ (s+C.period/2) = -φ s) → b = 0 ∧ C.ReflectionShift x₀ y₀ (C.period/2)) ∧
    ((∀ s,φ (-s) = φ s) ↔ C.positionCurvature t = 0 ∧ C.x t = x₀ ∧ C.y t = y₀) := by
  let θ := fun s => φ (s-t)
  have d (s : ℝ) : HasDerivAt θ (C.positionCurvature s) s := by
    apply ((angle (s-t)).comp s ((hasDerivAt_id' s).sub_const t)).congr_deriv
    rw [sub_add_cancel,mul_one]
  constructor
  · intro shift
    apply C.reflection_of_angle_shift (c:=0) shape d (half_pos C.period_pos)
    intro s
    dsimp only [θ]
    rw [show s+C.period/2-t = (s-t)+C.period/2 by ring,shift,zero_sub]
  · rw [C.center_iff_even_angle shape d]
    constructor
    · intro even s
      dsimp only [θ]
      rw [show 2*t-s-t = -(s-t) by ring,even]
    · intro even s
      have h := even (s+t)
      dsimp only [θ] at h
      rw [show 2*t-(s+t)-t = -s by ring,add_sub_cancel_right] at h
      exact h

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.phase_symmetry_tests
