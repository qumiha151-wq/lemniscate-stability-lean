import Migration.LocalFourier
import Migration.ScalarFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Fourier coefficients of the mean-zero stress primitive minus the
derivative of half the scaled square of the first jet. -/
def combined (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  (a k + (k:ℂ)^2*b k/2) / ((k:ℂ)*Complex.I)

theorem combined_eq (a b : ℤ → ℂ) (k : ℤ) :
    combined a b k = zeroPrim a k - (k:ℂ)*Complex.I*b k/2 := by
  by_cases hk : k = 0
  · simp [hk, combined, zeroPrim]
  have nz : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [combined, zeroPrim, div_eq_iff nz, sub_mul, div_mul_cancel₀ _ nz]
  linear_combination (k:ℂ)^2 * b k / 2 * Complex.I_mul_I

theorem factor_combined (F : Finset ℤ) (a b : ℤ → ℂ) (x : ℝ) :
    factor F (combined a b) x = factor F (zeroPrim a) x -
      factor F (fun k => (k:ℂ)*Complex.I*b k) x / 2 := by
  unfold factor
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [combined_eq]
  ring

theorem combined_velocity (F : Finset ℤ) (a b : ℤ → ℂ)
    {S : ℝ} {v w : ℝ → ℝ}
    (rep : ∀ x, S*v x^2 = (factor F b x).re)
    (dv : ∀ x, HasDerivAt v (w x) x) (x : ℝ) :
    (factor F (zeroPrim a) x).re - S*(v x*w x) = (factor F (combined a b) x).re := by
  have d : HasDerivAt (fun y => S*v y^2) (S*(w x*v x + v x*w x)) x := by
    simp only [sq]
    exact ((dv x).mul (dv x)).const_mul S
  have r : HasDerivAt (fun y => (factor F b y).re)
      (factor F (fun k => (k:ℂ)*Complex.I*b k) x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (factor_deriv F b x)
  rw [show (fun y => S*v y^2) = (fun y => (factor F b y).re) from funext rep] at d
  rw [factor_combined, Complex.sub_re, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_re, ← d.unique r]
  ring

theorem factor_re_bound (F : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    |(factor F c x).re| ≤ ∑ k ∈ F, ‖c k‖ := by
  apply (Complex.abs_re_le_norm _).trans
  unfold factor
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, dir_unit, mul_one]

theorem factor_re_diff (F : Finset ℤ) (a b : ℤ → ℂ) (x : ℝ) :
    |(factor F a x).re - (factor F b x).re| ≤ ∑ k ∈ F, ‖a k - b k‖ := by
  have h : factor F a x - factor F b x = factor F (fun k => a k - b k) x := by
    simp only [factor, sub_mul, Finset.sum_sub_distrib]
  rw [← Complex.sub_re, h]
  exact factor_re_bound ..

theorem combined_error (F : Finset ℤ) (a b c : ℤ → ℂ)
    {S : ℝ} {v w : ℝ → ℝ}
    (rep : ∀ x, S*v x^2 = (factor F b x).re)
    (dv : ∀ x, HasDerivAt v (w x) x) (x : ℝ) :
    |(factor F (zeroPrim a) x).re - S*(v x*w x) - (factor F c x).re| ≤
      ∑ k ∈ F, ‖combined a b k - c k‖ := by
  rw [combined_velocity F a b rep dv x]
  exact factor_re_diff ..

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.combined_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_combined
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.combined_velocity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_re_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_re_diff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.combined_error
