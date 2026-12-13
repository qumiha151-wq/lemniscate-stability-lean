import Migration.KernelPoisson
import Migration.KernelShift

/-! A weighted average bound with the exact normalization of circle energy. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 600000

theorem poisson_cost {F : ℝ → ℂ} (c : Continuous F) {q : ℝ} (hq : 0 ≤ q) (h : q < 1) :
    (1-q^2) * (period⁻¹ * (∫ x in (0:ℝ)..period, ‖F x‖))^2 ≤
      Laurent.circleEnergy (damp q F) := by
  have dn (x : ℝ) : ‖(1:ℂ) - (q:ℂ)*direction x‖ ≠ 0 :=
    sq_pos_iff.mp (poisson_den_pos hq h x)
  have ci : Continuous (fun x => ‖(1:ℂ) - (q:ℂ)*direction x‖⁻¹) :=
    Continuous.inv₀ (by unfold direction; fun_prop) dn
  have cancel (x : ℝ) : ‖(1:ℂ) - (q:ℂ)*direction x‖⁻¹ * ‖damp q F x‖ = ‖F x‖ := by
    rw [damp,norm_mul,inv_mul_cancel_left₀ (dn x)]
  have cs := Flow.interval_integral_mul_sq_le ci (damp_cont c q).norm period_pos.le
  simp_rw [cancel,inv_pow,poisson_integral hq h] at cs
  have hp := period_pos
  have hpq : 0 < 1-q^2 := by nlinarith
  change _ ≤ period⁻¹ * (∫ x in (0:ℝ)..period, ‖damp q F x‖^2)
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ (1-q^2)*(period⁻¹)^2)).trans_eq
  field_simp

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.poisson_cost
