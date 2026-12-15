import Migration.MildFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def eighth (t : ℝ) : ℝ := t ^ (1/8 : ℝ)

theorem eighth_cont : Continuous eighth :=
  continuous_id'.rpow_const (fun _ => Or.inr (by norm_num))

@[simp] theorem eighth_zero : eighth 0 = 0 := by
  rw [eighth,Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)]

theorem eighth_pos {t : ℝ} (hp : 0 < t) : 0 < eighth t := Real.rpow_pos_of_pos hp _

theorem eighth_pow {t : ℝ} (hp : 0 ≤ t) : eighth t ^ 8 = t := by
  rw [eighth,← Real.rpow_mul_natCast hp]
  norm_num

theorem eighth_sq {t : ℝ} (hp : 0 ≤ t) : eighth t ^ 2 = root t := by
  rw [root,eighth,← Real.rpow_mul_natCast hp]
  norm_num

theorem eighth_le {t u : ℝ} (hp : 0 ≤ t) (le : t ≤ u) : eighth t ≤ eighth u :=
  Real.rpow_le_rpow hp le (by norm_num)

theorem eighth_ratio {t u : ℝ} (ht : 0 < t) (hu : t/2 ≤ u) :
    eighth t ≤ 9/8 * eighth u ∧ eighth t ^ 5 ≤ 8/5 * eighth u ^ 5 := by
  have pu := (half_pos ht).trans_le hu
  have ep := eighth_pos pu
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rw [mul_pow,eighth_pow ht.le,eighth_pow pu.le]
    linarith
  · apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 5 8,pow_mul,pow_mul,
      eighth_pow ht.le,eighth_pow pu.le]
    have a := pow_le_pow_left₀ (half_pos ht).le hu 5
    linarith only [a,pow_pos pu 5]

theorem allowance_pair {t : ℝ} (ht : 0 ≤ t) :
    allowance 0 t = t ∧ allowance 2 t = 2 * eighth t^4 := by
  constructor
  · norm_num [allowance]
  · rw [allowance,eighth,← Real.rpow_mul_natCast ht]
    norm_num

def span (r : ℝ) : ℝ := (1/(9*r))^4

theorem span_pos {r : ℝ} (hr : 0 < r) : 0 < span r := by unfold span; positivity

theorem span_small {r : ℝ} (hr : 3 ≤ r) : span r < (1/25 : ℝ)^4 := by
  have : 0 < r := by linarith
  unfold span
  apply pow_lt_pow_left₀ _ (by positivity) (by decide)
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem span_rate {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (short : t ≤ span r) :
    r * eighth t^2 ≤ 1/9 := by
  have p : 0 < eighth t := eighth_pos ht
  have le : eighth t ^ 2 ≤ 1/(9*r) := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← pow_mul,eighth_pow ht.le]
    exact short
  exact (mul_le_mul_of_nonneg_left le hr.le).trans_eq (by field_simp)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.eighth_pow
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.eighth_sq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.eighth_ratio
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.allowance_pair
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.span_small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.span_rate
