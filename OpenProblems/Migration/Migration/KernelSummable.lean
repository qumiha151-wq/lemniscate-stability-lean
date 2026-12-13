import Migration.KernelSymbol

namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget

/-- Polynomial factors of every order are allowed, since the quartic
exponential is bounded on the lattice by a geometric sequence. -/
theorem symbol_summable_all (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℤ => ‖(symbol m (h*n):ℂ)‖) := by
  have leg : Summable (fun k : ℕ => (k:ℝ)^m * Real.exp (-(h^4) * (k:ℝ)^4)) := by
    apply (Real.summable_pow_mul_exp_neg_nat_mul m (by positivity : 0 < h^4)).of_nonneg_of_le
    · intro k
      positivity
    · intro k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by simp [show 0 ≤ h^4 by positivity])
      exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) k
  have coeff (x : ℝ) : ‖(symbol m (h*x) : ℂ)‖ =
      h^m * (|x|^m * Real.exp (-(h^4) * x^4)) := by
    simp only [symbol, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hh,
      abs_of_pos (Real.exp_pos _), mul_pow, neg_mul, mul_assoc]
  simp_rw [coeff]
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa using leg.mul_left (h^m)
  · simpa [(show Even 4 by decide).neg_pow] using leg.mul_left (h^m)

theorem symbol_summable (m : ℕ) (hm : m ≤ 3) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℤ => ‖(symbol m (h*n):ℂ)‖) := by
  have _ := hm
  exact symbol_summable_all m hh

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_summable_all
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.symbol_summable
