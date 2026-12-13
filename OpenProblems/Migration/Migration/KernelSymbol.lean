import Migration.KernelRecurrence

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget

def symbol (n : ℕ) (x : ℝ) : ℝ := x^n * Real.exp (-(x^4))

private theorem symbol_smooth (n : ℕ) : ContDiff ℝ ∞ (symbol n) := by
  unfold symbol
  fun_prop

theorem symbol_diff (n : ℕ) (x : ℝ) : HasDerivAt (symbol n) (deriv (symbol n) x) x :=
  ((symbol_smooth n).differentiable (by simp) x).hasDerivAt

theorem symbol_cont (n : ℕ) : Continuous (deriv (symbol n)) :=
  (contDiff_infty_iff_deriv.mp (symbol_smooth n)).2.continuous

private theorem square_eq (n : ℕ) (x : ℝ) :
    symbol n x ^ 2 = x^(2*n) * Real.exp (-2*x^4) := by
  rw [symbol, mul_pow, ← pow_mul, Nat.mul_comm n 2, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem symbol_sq_integrable (n : ℕ) : Integrable (fun x : ℝ => (symbol n x)^2) := by
  simp_rw [square_eq]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, kernel_integrable (2*n)⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, (even_two_mul n).neg_pow, (show Even 4 by decide).neg_pow,
    neg_preimage, neg_Iio, neg_zero]
  exact kernel_integrable (2*n)

theorem symbol_sq_integral (n : ℕ) : (∫ x : ℝ, (symbol n x)^2) = I (2*n) := by
  unfold I
  rw [← integral_comp_abs]
  simp only [square_eq, (even_two_mul n).pow_abs, (show Even 4 by decide).pow_abs]

private theorem d_zero :
    (fun x => deriv (symbol 0) x ^ 2) = fun x => (16:ℝ) * symbol 3 x ^ 2 := by
  funext x
  have dz : HasDerivAt (symbol 0) _ x :=
    (hasDerivAt_pow 0 x).mul ((hasDerivAt_pow 4 x).neg.exp)
  rw [dz.deriv]
  norm_num [symbol]
  ring

private theorem d_step (n : ℕ) :
    (fun x => deriv (symbol (n+1)) x ^ 2) = fun x =>
      ((n:ℝ)+1)^2 * symbol n x ^ 2 - (8*((n:ℝ)+1)) * symbol (n+2) x ^ 2 +
        16 * symbol (n+4) x ^ 2 := by
  funext x
  have d : HasDerivAt (symbol (n+1)) _ x :=
    (hasDerivAt_pow (n+1) x).mul ((hasDerivAt_pow 4 x).neg.exp)
  rw [d.deriv]
  simp only [symbol, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, pow_add]
  norm_num
  ring

theorem symbol_deriv_sq_integrable (n : ℕ) :
    Integrable (fun x : ℝ => (deriv (symbol n) x)^2) := by
  cases n with
  | zero =>
    rw [d_zero]
    exact (symbol_sq_integrable 3).const_mul _
  | succ n =>
    rw [d_step]
    exact (((symbol_sq_integrable n).const_mul _).sub
      ((symbol_sq_integrable (n+2)).const_mul _)).add ((symbol_sq_integrable (n+4)).const_mul _)

theorem symbol_deriv_sq_succ (n : ℕ) :
    (∫ x : ℝ, (deriv (symbol (n+1)) x)^2) = (8*(n:ℝ)+5)/4 * I (2*n) := by
  have a := (symbol_sq_integrable n).const_mul (((n:ℝ)+1)^2)
  have b := (symbol_sq_integrable (n+2)).const_mul (8*((n:ℝ)+1))
  have c := (symbol_sq_integrable (n+4)).const_mul 16
  rw [d_step, integral_add (a.sub' b) c, integral_sub a b]
  simp only [integral_const_mul, symbol_sq_integral]
  rw [show 2*(n+4) = (2*n+4)+4 by omega, recurrence (2*n+4),
    show 2*(n+2) = 2*n+4 by omega, recurrence (2*n)]
  push_cast
  ring

theorem symbol_sq_zero : (∫ x : ℝ, (symbol 0 x)^2) = I 0 := symbol_sq_integral 0

theorem symbol_sq_one : (∫ x : ℝ, (symbol 1 x)^2) = I 2 := symbol_sq_integral 1

theorem symbol_sq_two : (∫ x : ℝ, (symbol 2 x)^2) = I 0 / 8 := by
  rw [symbol_sq_integral, show 2*2 = 0+4 by decide, recurrence]
  norm_num
  ring

theorem symbol_sq_three : (∫ x : ℝ, (symbol 3 x)^2) = 3 * I 2 / 8 := by
  rw [symbol_sq_integral, show 2*3 = 2+4 by decide, recurrence]
  norm_num
  ring

theorem symbol_deriv_sq_zero : (∫ x : ℝ, (deriv (symbol 0) x)^2) = 6 * I 2 := by
  rw [d_zero, integral_const_mul, symbol_sq_three]
  ring

theorem symbol_deriv_sq_one : (∫ x : ℝ, (deriv (symbol 1) x)^2) = 5 * I 0 / 4 := by
  rw [symbol_deriv_sq_succ 0]
  norm_num
  ring

theorem symbol_deriv_sq_two : (∫ x : ℝ, (deriv (symbol 2) x)^2) = 13 * I 2 / 4 := by
  rw [symbol_deriv_sq_succ 1]
  norm_num
  ring

theorem symbol_deriv_sq_three : (∫ x : ℝ, (deriv (symbol 3) x)^2) = 21 * I 0 / 32 := by
  rw [symbol_deriv_sq_succ 2, show 2*2 = 0+4 by decide, recurrence]
  norm_num
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_diff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_integrable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_integrable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_succ
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_two
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_sq_three
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_two
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_deriv_sq_three
