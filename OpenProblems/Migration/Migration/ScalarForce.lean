import Migration.ScalarIntegrals
import Migration.ScalarDual

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

theorem centeredPrimitive_smooth {f : ℝ → ℝ → ℝ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => centeredPrimitive (f z.1) z.2) :=
  (flatPrimitive_smooth sf).sub ((meanOffset_smooth sf).comp contDiff_fst)

theorem labelCurvature_scale (m : ℝ) (g : ℂ) (f : ℝ → ℝ) :
    labelCurvature m g f = fun x => m⁻¹ * labelCurvature 1 g f x := by
  funext x
  simp only [labelCurvature,div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

/-- A constant real multiplier commutes with the totalized derivative,
including at points where the underlying function is not differentiable. -/
theorem labelDeriv_scale (m : ℝ) (g : ℂ) (f : ℝ → ℝ) (a : ℝ) (z : ℝ → ℝ) :
    labelDeriv m g f (fun x => a*z x) =
      fun x => (m⁻¹ * a) * labelDeriv 1 g f z x := by
  funext x
  simp only [labelDeriv,deriv_const_mul_field,one_mul,mul_inv_rev]
  ring

theorem rawForce_scale (f : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (s x : ℝ) (hp : 0 < ρ s) :
    (ρ s)^4 * rawForce f ρ s x = ρ s * rawForce f (fun _ => 1) s x := by
  unfold rawForce
  dsimp only
  rw [labelCurvature_scale (ρ s),labelDeriv_scale (ρ s),labelDeriv_scale (ρ s)]
  field_simp [hp.ne']

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centeredPrimitive_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.rawForce_scale

