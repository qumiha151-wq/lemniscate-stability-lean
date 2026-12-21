import Migration.Carrier.PhaseDifferential

/-! # The two principal directions have exactly opposite rates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z : ℂ}

theorem weight_mul (z : ℂ) : weight z * z = (‖z‖:ℂ)^4 := by
  rw [weight_eq,mul_assoc,Complex.conj_mul']
  ring

theorem weight_act (u : z ≠ 0) (w : ℂ) :
    weight z * w = ((‖z‖^4:ℝ):ℂ) * (w/z) := by
  rw [Complex.ofReal_pow,← weight_mul,mul_assoc,mul_div_cancel₀ _ u]

theorem quotient_rate (u : z ≠ 0) (a : ℂ) :
    phaseRate z a / z = conj (a/z) / ((‖z‖^4:ℝ):ℂ) := by
  have b := Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr u))
  rw [eq_div_iff b,mul_comm,← weight_act u,rate_eq u]

theorem phase_symbol (u : z ≠ 0) (y : ℂ) :
    phaseRate z (z*y) = z * (conj y / ((‖z‖^4:ℝ):ℂ)) := by
  have h := quotient_rate u (z*y)
  rw [mul_div_cancel_left₀ _ u] at h
  rw [← h,mul_div_cancel₀ _ u]

theorem tangent_symbol (u : z ≠ 0) :
    phaseRate z z = ((‖z‖^4:ℝ):ℂ)⁻¹ * z := by
  simpa [mul_comm] using phase_symbol u 1

theorem normal_symbol (u : z ≠ 0) :
    phaseRate z (z*Complex.I) = -((‖z‖^4:ℝ):ℂ)⁻¹ * (z*Complex.I) := by
  rw [phase_symbol u,Complex.conj_I,div_eq_mul_inv]
  ring

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.weight_mul
#print axioms MigrationGeometry.Carrier.Modulation.weight_act
#print axioms MigrationGeometry.Carrier.Modulation.quotient_rate
#print axioms MigrationGeometry.Carrier.Modulation.phase_symbol
#print axioms MigrationGeometry.Carrier.Modulation.tangent_symbol
#print axioms MigrationGeometry.Carrier.Modulation.normal_symbol
