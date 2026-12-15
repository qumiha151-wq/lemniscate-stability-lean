import Migration.MildRead

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def root (v : ℝ) : ℝ := v ^ (1/4 : ℝ)
theorem root_pos {v : ℝ} (hv : 0 < v) : 0 < root v := Real.rpow_pos_of_pos hv _
theorem root_pow {v : ℝ} (hv : 0 ≤ v) : root v ^ 4 = v := by
  rw [root,← Real.rpow_mul_natCast hv]
  norm_num

theorem root_le {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) : root v ≤ root w :=
  Real.rpow_le_rpow hv h (by norm_num)

theorem root_small {v : ℝ} (hv : 0 ≤ v) (h : v ≤ (1/25:ℝ)^4) : root v ≤ 1/25 := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num)
  rwa [root_pow hv]

theorem amp_sum (m : ℕ) {v : ℝ} (hv : 0 < v) :
    Summable (fun n : ℤ => ‖amp m v n‖) := by
  have h := root_pos hv
  apply ( (symbol_summable_all m h).mul_left ‖(Complex.I/(root v:ℂ))^m‖ ).congr
  intro n
  rw [← norm_mul, ← amp_eq m h n, root_pow hv.le]

theorem amp_norm (m : ℕ) (v : ℝ) (n : ℤ) :
    ‖amp m v n‖ = Real.exp (-v*(n:ℝ)^4) * ‖(Complex.I*(n:ℂ))^m‖ := by
  rw [amp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem bounded_term {v w C : ℝ} (vw : v ≤ w) (m : ℕ) (x : ℝ) (n : ℤ)
    {z : ℂ} (c : ‖z‖ ≤ C) :
    ‖amp m w n * (z * Field.wave n x)‖ ≤ ‖amp m v n‖ * C := by
  rw [norm_mul,norm_mul,Field.norm_wave,mul_one]
  refine mul_le_mul ?_ c (norm_nonneg _) (norm_nonneg _)
  rw [amp_norm,amp_norm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg vw) (by positivity))) (norm_nonneg _)

/-- Differentiate a single mode after propagating it to a fixed future time.
The entire principal term cancels. -/
theorem backward_mode {u : ℝ → ℂ} {s : ℝ} {g : ℂ} (m : ℕ) (x T : ℝ) (n : ℤ)
    (d : HasDerivAt u (g - (n:ℂ)^4 * u s) s) :
    HasDerivAt (fun r => amp m (T-r) n * (u r * Field.wave n x))
      (amp m (T-s) n * (g * Field.wave n x)) s := by
  have w := ((((hasDerivAt_id' s).const_sub T).neg).mul_const ((n:ℝ)^4)).exp.ofReal_comp
  apply ((w.mul_const ((Complex.I*(n:ℂ))^m)).mul (d.mul_const (Field.wave n x))).congr_deriv
  simp only [amp,Pi.neg_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_intCast]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.root_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.root_pow
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.root_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.root_small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.amp_sum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.bounded_term
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.backward_mode
