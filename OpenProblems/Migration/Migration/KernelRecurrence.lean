import Migration.ClockworkFinal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget

def I (n : ℕ) : ℝ := 2 * ∫ x in Ioi (0:ℝ), x^n * Real.exp (-2*x^4)

theorem kernel_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ => x^n * Real.exp (-2*x^4)) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_ofNat] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 4) (s := (n:ℝ)) (b := 2)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by norm_num)

/-- The flux at infinity vanishes by integrability of the primitive
and its derivative. No special-function evaluation is needed. -/
theorem recurrence (n : ℕ) : I (n+4) = ((n:ℝ)+1)/8 * I n := by
  let F := fun (m : ℕ) (x : ℝ) => x^m * Real.exp (-2*x^4)
  let A := fun x => ((n:ℝ)+1) * F n x
  let B := fun x => (8:ℝ) * F (n+4) x
  have d (x : ℝ) : HasDerivAt (F (n+1)) (A x - B x) x := by
    apply ((hasDerivAt_pow (n+1) x).mul (((hasDerivAt_pow 4 x).const_mul (-2)).exp)).congr_deriv
    simp only [A, B, F, Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, pow_add]
    norm_num
    ring
  have ha : IntegrableOn A (Ioi 0) := (kernel_integrable n).const_mul _
  have hb : IntegrableOn B (Ioi 0) := (kernel_integrable (n+4)).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := F (n+1)) (f' := fun x => A x - B x) (a := 0) (fun x _ => d x) (ha.sub hb)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => d x) (ha.sub hb)
      (kernel_integrable (n+1)))
  rw [integral_sub ha hb] at h
  simp only [A, B, integral_const_mul] at h
  rw [show F (n+1) 0 = 0 by simp [F]] at h
  change 2 * (∫ x in Ioi (0:ℝ), F (n+4) x) =
    ((n:ℝ)+1)/8 * (2 * ∫ x in Ioi (0:ℝ), F n x)
  linear_combination -h / 4

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.kernel_integrable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.recurrence
