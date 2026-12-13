import Migration.VariationImmersion
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow
set_option backward.isDefEq.respectTransparency false

/-- At any upper contact the vertical projection annihilates the tangent,
so only the normal component of a velocity contributes to the height. -/
theorem at_top {γ : ℝ → ℂ} {x : ℝ} (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ u, deriv γ u ≠ 0) (top : ∀ y, (γ y).im ≤ (γ x).im) (v : ℂ) :
    v.im = inner ℝ v (normal γ x) * (normal γ x).im := by
  have hm : IsLocalMax (fun u => (γ u).im) x := Filter.Eventually.of_forall top
  have hd : HasDerivAt (fun u => (γ u).im) (speed γ x * Complex.imCLM (tangent γ x)) x := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      (position_hasDerivAt sm reg x)).congr_deriv
    rw [map_smul,smul_eq_mul]
  have ht : Complex.imCLM (tangent γ x) = 0 :=
    (mul_eq_zero.mp (hm.hasDerivAt_eq_zero hd)).resolve_left (speed_pos reg x).ne'
  have h := congrArg Complex.imCLM (complex_unit_frame_decomposition (tangent_unit reg x) v)
  rw [map_add,map_smul,map_smul,ht,smul_zero,zero_add,smul_eq_mul] at h
  exact h

theorem normal_im_le {γ : ℝ → ℂ} (reg : ∀ u, deriv γ u ≠ 0) (x : ℝ) :
    |(normal γ x).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (normal_unit reg x)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.at_top
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.normal_im_le
