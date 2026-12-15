import Migration.MildRead
import Migration.MildLimit
import Migration.MildProject

open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes

variable {f : ℝ → ℂ}

private theorem spatial_smooth (sm : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using sm
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private theorem spatial_series (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (m : ℕ) (x v : ℝ) :
    readout m v f x = ∑' n : ℤ, (Real.exp (-v*(n:ℝ)^4):ℂ) *
      (coeff (iteratedDeriv m f) n * Field.wave n x) := by
  simp only [readout, amp, jet_coeff sm per, mul_assoc]

/-- The absolute Fourier series of the spatial derivative dominates the
damped series uniformly down to zero elapsed time. -/
theorem readout_cont (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (m : ℕ) (x : ℝ) : ContinuousOn (fun v => readout m v f x) (Ici 0) := by
  simp_rw [spatial_series sm per]
  apply continuousOn_tsum (f := fun n : ℤ => fun v : ℝ =>
    (Real.exp (-v*(n:ℝ)^4):ℂ) * (coeff (iteratedDeriv m f) n * Field.wave n x))
    _ (smooth_abs (spatial_smooth sm m) (periodic_iterated per m))
  · intro n v hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_mul, Field.norm_wave, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (by positivity)))
  · intro n
    fun_prop

theorem readout_zero (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (m : ℕ) (x : ℝ) : readout m 0 f x = iteratedDeriv m f x := by
  rw [spatial_series sm per]
  simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
    (smooth_series (spatial_smooth sm m) (periodic_iterated per m) x).tsum_eq

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_zero
