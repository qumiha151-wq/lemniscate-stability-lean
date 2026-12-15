import Migration.TargetFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel

variable (P : ℕ → Panel) (k : ℕ → ℝ)

def credit (i : ℕ) :=
  Real.exp (-(∑ j ∈ Finset.range i, bill P k j)) / 10^19

/-- The error allocated to a single piece. -/
def quota (i : ℕ) := bill P k i * credit P k (i+1)

theorem credit_pos (i : ℕ) : 0 < credit P k i := by unfold credit; positivity

theorem upper (i : ℕ) : credit P k i ≤ 1/10^19 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  apply Finset.sum_nonneg
  intro j _
  have sp := (P j).size
  unfold bill
  positivity

theorem step (i : ℕ) :
    credit P k i = Real.exp (bill P k i)*credit P k (i+1) := by
  rw [credit,credit,Finset.sum_range_succ,←mul_div_assoc,←Real.exp_add]
  congr 2
  ring

theorem decrease (i : ℕ) :
    credit P k (i+1) + quota P k i ≤ credit P k i := by
  have d := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (bill P k i)) (credit_pos P k (i+1)).le
  rw [←step P k i] at d
  unfold quota
  linarith only [d]

theorem balance (i : ℕ) :
    credit P k (i+1)^2 * Real.exp (charge P k i) = (1/10^19)^2 := by
  unfold credit charge
  rw [div_pow,div_mul_eq_mul_div,← Real.exp_nat_mul,← Real.exp_add]
  norm_num

theorem bounded_ratio {i : ℕ} (cap : bill P k i ≤ 1/4) :
    2*credit P k i ≤ 3*credit P k (i+1) := by
  have b : 2/3 ≤ Real.exp (-(bill P k i)) := by
    linarith only [Real.add_one_le_exp (-(bill P k i)),cap]
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at b
  rw [step P k i]
  linarith only [mul_le_mul_of_nonneg_right b (credit_pos P k (i+1)).le]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.credit_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.decrease
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.balance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.bounded_ratio
