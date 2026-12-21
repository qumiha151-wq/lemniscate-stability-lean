import Migration.Carrier.FieldLaw

/-! # Recover the five fields from derivatives of the actual immersion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

def frame (X : ℝ → ℂ) (x : ℝ) := deriv X x * conj (T x)

def fields (X : ℝ → ℝ → ℂ) (τ x : ℝ) : Fields :=
  let z := frame (X τ)
  (z x,deriv z x,deriv (deriv z) x,deriv (deriv (deriv z)) x,dt X τ x)

def weighted (X : ℝ → ℝ → ℂ) (τ x : ℝ) :=
  Flow.speed (X τ) x ^3 * normalDefect X τ x

theorem frame_eq {X Z : ℝ → ℂ} (a : deriv X = Z*T) : frame X = Z := by
  funext x
  rw [frame,a,Pi.mul_apply,mul_assoc,Complex.mul_conj',T_norm]
  simp

theorem frame_rep (X : ℝ → ℂ) : deriv X = frame X * T := by
  funext x
  rw [Pi.mul_apply,frame,mul_assoc,Complex.conj_mul',T_norm]
  simp

theorem frame_norm (X : ℝ → ℂ) (x : ℝ) : Flow.speed X x = ‖frame X x‖ :=
  speed_product (frame_rep X) x

theorem frame_smooth {X : ℝ → ℂ} (d : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (frame X) :=
  (smooth_deriv d).mul (Complex.conjCLE.contDiff.comp T_smooth)

theorem weighted_law (d : ContDiff ℝ ∞ (X τ)) (u : frame (X τ) x ≠ 0) :
    weighted X τ x = law x (fields X τ x) := by
  rw [weighted,frame_norm]
  have h := frame_smooth d
  exact Modulation.split (frame_rep _) h u (log_first h u) (log_second h u) _

theorem weighted_zero (u : frame (X τ) x ≠ 0) :
    weighted X τ x = 0 ↔ normalDefect X τ x = 0 := by
  rw [weighted,frame_norm,mul_eq_zero,or_iff_right (pow_ne_zero 3 (norm_ne_zero_iff.mpr u))]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.frame_eq
#print axioms MigrationGeometry.Carrier.Modulation.frame_rep
#print axioms MigrationGeometry.Carrier.Modulation.frame_smooth
#print axioms MigrationGeometry.Carrier.Modulation.weighted_law
#print axioms MigrationGeometry.Carrier.Modulation.weighted_zero
