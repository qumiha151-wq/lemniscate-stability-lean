import Migration.KernelPeriodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The action of a periodic multiplier on bounded and square-integrable data. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes
set_option maxHeartbeats 750000

def op (K f : ℝ → ℂ) (x : ℝ) : ℂ :=
  period⁻¹ • ∫ y in (0:ℝ)..period, K y * f (x-y)

theorem op_norm (K f : ℝ → ℂ) (x : ℝ) :
    ‖op K f x‖ ≤ period⁻¹ * ∫ y in (0:ℝ)..period, ‖K y‖ * ‖f (x-y)‖ := by
  rw [op,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr period_pos.le)
  apply (intervalIntegral.norm_integral_le_integral_norm period_pos.le).trans_eq
  simp only [norm_mul]

variable {m : ℕ} {h A B F : ℝ} {f : ℝ → ℂ}

theorem Bounds.op_sup (b : Bounds m h A B) (hh : 0 < h) (c : Continuous f)
    (hf : ∀ y, ‖f y‖ ≤ F) (x : ℝ) :
    ‖op (kernel m h) f x‖ ≤ A*F := by
  have cf : Continuous (fun y => ‖f (x-y)‖) := (c.comp (continuous_const.sub continuous_id')).norm
  have ck := (kernel_cont m hh).norm
  have hF := (norm_nonneg _).trans (hf 0)
  apply (op_norm _ _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right b.1 hF)
  rw [meanNorm,mul_assoc,← intervalIntegral.integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr period_pos.le)
  exact intervalIntegral.integral_mono_on period_pos.le
    ((ck.mul cf).intervalIntegrable ..) ((ck.mul continuous_const).intervalIntegrable ..)
    (fun _ _ => mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))

theorem op_energy {K : ℝ → ℂ} (ck : Continuous K) (c : Continuous f)
    (p : Function.Periodic f period) (x : ℝ) :
    ‖op K f x‖^2 ≤ Laurent.circleEnergy K * Laurent.circleEnergy f := by
  have cf : Continuous (fun y => ‖f (x-y)‖) := (c.comp (continuous_const.sub continuous_id')).norm
  have per : Function.Periodic (fun y => ‖f y‖^2) period := fun y => by simp only [p y]
  have cs := Flow.interval_integral_mul_sq_le ck.norm cf period_pos.le
  have eq : (∫ y in (0:ℝ)..period, ‖f (x-y)‖^2) = ∫ y in (0:ℝ)..period, ‖f y‖^2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => ‖f y‖^2) x,sub_zero]
    simpa only [sub_add_cancel,zero_add] using per.intervalIntegral_add_eq (x-period) 0
  rw [eq] at cs
  apply (pow_le_pow_left₀ (norm_nonneg _) (op_norm K f x) 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans_eq
  change _ = (period⁻¹ * ∫ y in (0:ℝ)..period, ‖K y‖^2) *
    (period⁻¹ * ∫ y in (0:ℝ)..period, ‖f y‖^2)
  ring

theorem Bounds.op_square (b : Bounds m h A B) (hh : 0 < h) (c : Continuous f)
    (p : Function.Periodic f period) (x : ℝ) :
    ‖op (kernel m h) f x‖^2 * h ≤ B^2 * Laurent.circleEnergy f := by
  have nn : 0 ≤ Laurent.circleEnergy f :=
    mul_nonneg (inv_nonneg.mpr period_pos.le)
      (intervalIntegral.integral_nonneg_of_forall period_pos.le (fun _ => sq_nonneg _))
  apply (mul_le_mul_of_nonneg_right (op_energy (kernel_cont m hh) c p x) hh.le).trans
  rw [mul_comm _ h,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.2 nn

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Bounds.op_sup
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.op_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Bounds.op_square
