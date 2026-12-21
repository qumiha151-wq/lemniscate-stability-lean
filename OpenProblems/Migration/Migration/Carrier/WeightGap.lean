import Migration.Carrier.MovingVertical

/-! # Rationalize the inverse weight without a division by the step size -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable {D : Scale} {x e : ℝ}

def gap (D : Scale) (e : ℝ) :=
  inner ℝ (D.value e + D.z) D.f / (‖D.value e‖ + ‖D.z‖)

def invGap (D : Scale) (e : ℝ) :=
  -(D.gap e * (‖D.value e‖^2 + ‖D.value e‖*‖D.z‖ + ‖D.z‖^2)) /
    (‖D.value e‖^3 * ‖D.z‖^4)

theorem norm_gap (u : D.z ≠ 0) (e : ℝ) :
    ‖D.value e‖ - ‖D.z‖ = e^2 * D.gap e := by
  have m : D.value e - D.z = e^2 • D.f := by
    rw [value,add_sub_cancel_left,Complex.real_smul,Complex.ofReal_pow]
  have b : 0 < ‖D.value e‖ + ‖D.z‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr u)
  rw [gap,← mul_div_assoc,eq_div_iff b.ne',← real_inner_smul_right,← m,
    inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

theorem inverse_gap (u : D.z ≠ 0) (v : D.value e ≠ 0) :
    (‖D.value e‖^3 * ‖D.z‖)⁻¹ = (‖D.z‖^4)⁻¹ + e^2*D.invGap e := by
  rw [invGap,← mul_div_assoc,mul_neg,← mul_assoc,← norm_gap u]
  have a := norm_pos_iff.mpr u
  have b := norm_pos_iff.mpr v
  field_simp
  ring

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.norm_gap
#print axioms MigrationGeometry.Carrier.Modulation.Scale.inverse_gap
