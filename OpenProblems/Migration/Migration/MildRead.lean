import Migration.MildExpand

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def amp (m : ℕ) (v : ℝ) (n : ℤ) : ℂ :=
  (Real.exp (-v*(n:ℝ)^4):ℂ) * (Complex.I*(n:ℂ))^m

def readout (m : ℕ) (v : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, amp m v n * (coeff f n * Field.wave n x)

theorem amp_eq (m : ℕ) {h : ℝ} (hh : 0 < h) (n : ℤ) :
    amp m (h^4) n = (Complex.I/(h:ℂ))^m * (symbol m (h*n) : ℂ) := by
  simp only [amp,symbol,mul_pow,neg_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_intCast,div_pow]
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem readout_sum (m : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℂ} (c : Continuous f)
    (per : Function.Periodic f period) (x : ℝ) :
    HasSum (fun n : ℤ => amp m (h^4) n * (coeff f n * Field.wave n x))
      ((Complex.I/(h:ℂ))^m * op (kernel m h) f x) := by
  apply ((expand_op (symbol_summable_all m hh) c per x).mul_left ((Complex.I/(h:ℂ))^m)).congr_fun
  intro n
  rw [amp_eq m hh]
  ring

theorem readout_norm (m : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℂ} (c : Continuous f)
    (per : Function.Periodic f period) (x : ℝ) :
    ‖readout m (h^4) f x‖ = ‖op (kernel m h) f x‖ / h^m := by
  rw [readout,(readout_sum m hh c per x).tsum_eq,norm_mul,norm_pow,
    norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [one_div,inv_pow,mul_comm,div_eq_mul_inv]

theorem Bounds.readout_sup {m : ℕ} {h A B F : ℝ} (b : Bounds m h A B)
    (hh : 0 < h) {f : ℝ → ℂ} (c : Continuous f) (per : Function.Periodic f period)
    (hf : ∀ y, ‖f y‖ ≤ F) (x : ℝ) : ‖readout m (h^4) f x‖ ≤ A*F/h^m := by
  rw [readout_norm m hh c per]
  exact div_le_div_of_nonneg_right (b.op_sup hh c hf x) (by positivity)

theorem Bounds.readout_l2 {m : ℕ} {h A B : ℝ} (b : Bounds m h A B)
    (hh : 0 < h) {f : ℝ → ℂ} (c : Continuous f) (per : Function.Periodic f period)
    (x : ℝ) : ‖readout m (h^4) f x‖^2 * h^(2*m+1) ≤ B^2 * Laurent.circleEnergy f := by
  rw [readout_norm m hh c per]
  apply le_trans _ (b.op_square hh c per x)
  rw [pow_succ h, mul_comm 2 m,pow_mul,div_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.amp_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_sum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_norm
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Bounds.readout_sup
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Bounds.readout_l2
