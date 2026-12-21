import Migration.Carrier.StationaryWave
import Migration.CurveKinematics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Speed and direction from the complex logarithmic derivative of the velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem real_pair (z w : ℂ) : inner ℝ z w = (w * conj z).re := rfl

theorem weighted_inner (z a : ℂ) : inner ℝ z (a*z) = a.re * ‖z‖^2 := by
  rw [real_pair,mul_assoc,Complex.mul_conj',← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem norm_rate {q : ℂ} (h : HasDerivAt U (q*U x) x) (u : U x ≠ 0) :
    HasDerivAt (fun y => ‖U y‖) (q.re * ‖U x‖) x := by
  have p := norm_pos_iff.mpr u
  have d := h.norm_sq.sqrt (sq_pos_of_pos p).ne'
  simp only [Real.sqrt_sq (norm_nonneg _),weighted_inner] at d
  apply d.congr_deriv
  field_simp

def logSlope (U : ℝ → ℂ) (x : ℝ) := deriv U x / U x

theorem with_log (d : DifferentiableAt ℝ U x) (p : U x ≠ 0) :
    HasDerivAt U (logSlope U x * U x) x :=
  d.hasDerivAt.congr_deriv (div_mul_cancel₀ _ p).symm

theorem speed_rate (d : DifferentiableAt ℝ (deriv γ) x) (p : deriv γ x ≠ 0) :
    HasDerivAt (Flow.speed γ) ((logSlope (deriv γ) x).re * Flow.speed γ x) x :=
  norm_rate (with_log d p) p

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.weighted_inner
#print axioms MigrationGeometry.Carrier.Modulation.norm_rate
#print axioms MigrationGeometry.Carrier.Modulation.speed_rate
