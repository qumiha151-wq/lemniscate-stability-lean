import Migration.Carrier.LogarithmicSpeed

/-! # An intrinsic curvature formula without choosing any tangent angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem tangent_ratio (γ : ℝ → ℂ) :
    Flow.tangent γ = fun y => deriv γ y / (Flow.speed γ y : ℂ) := by
  funext y
  rw [Flow.tangent,Flow.arcDerivative,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

theorem tangent_rate (d : DifferentiableAt ℝ (deriv γ) x) (p : deriv γ x ≠ 0) :
    HasDerivAt (Flow.tangent γ)
      ((logSlope (deriv γ) x - ((logSlope (deriv γ) x).re:ℂ))*Flow.tangent γ x) x := by
  have s : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p
  rw [tangent_ratio]
  apply ((with_log d p).div (speed_rate d p).ofReal_comp
    (Complex.ofReal_ne_zero.mpr s)).congr_deriv
  rw [Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr s]


theorem tangent_norm (p : deriv γ x ≠ 0) : ‖Flow.tangent γ x‖ = 1 := by
  rw [tangent_ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,Flow.speed,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr p)]

theorem curvature (d : DifferentiableAt ℝ (deriv γ) x) (p : deriv γ x ≠ 0) :
    Flow.curvature γ x = (logSlope (deriv γ) x).im / Flow.speed γ x := by
  rw [Flow.curvature,(tangent_rate d p).deriv,mul_left_comm,Complex.conj_mul',
    tangent_norm p,Complex.ofReal_one,one_pow,mul_one,Complex.sub_im,Complex.ofReal_im,sub_zero]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.tangent_rate
#print axioms MigrationGeometry.Carrier.Modulation.curvature
