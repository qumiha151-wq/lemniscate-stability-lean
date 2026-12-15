import Migration.GridMesh

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def units (i : ℕ) := ∑ j ∈ Finset.range (i+1), fee (slot j)
def bits (i : ℕ) := 71 + 100*units i / (69*scale)
def limit (i : ℕ) : ℝ := 1/2^bits i

variable {i : ℕ}

theorem total_fee : ∑ i ∈ Finset.range 454, fee (slot i) = 1471671853470372301790649750 := by
  simpa only [slot,count,cost_sum] using totals fee rows

theorem bit_bounds (hi : i ≤ 453) : 71 ≤ bits i ∧ bits i ≤ 183 := by
  have h : units i ≤ 1471671853470372301790649750 := by
    rw [←total_fee]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [bits]
  have u : 100*units i / (69*scale) < 113 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 69*scale)).mpr
      (lt_of_le_of_lt (Nat.mul_le_mul_left 100 h) (by decide))
  exact ⟨Nat.le_add_right .., Nat.add_le_add_left (Nat.le_of_lt_succ u) 71⟩

theorem price (j : ℕ) :
    (∑ n ∈ Finset.range (j+1), cost n) = (units j:ℝ)/scale := by
  unfold cost units
  rw [←Finset.sum_div,Nat.cast_sum]

theorem log_bound (j : ℕ) :
    (∑ n ∈ Finset.range (j+1), cost n) ≤
      ((100*units j / (69*scale)+1 : ℕ):ℝ) * Real.log 2 := by
  let m := 100*units j / (69*scale)+1
  have p : 0 < 69*scale := by decide
  have z : 100*units j < m*(69*scale) := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have t : 100*(units j:ℝ) < (m:ℝ)*(69*scale) := by exact_mod_cast z
  have y : (69:ℝ)/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  rw [price]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg m))
  rw [div_le_iff₀ (show (0:ℝ)<scale by norm_num [scale])]
  linarith only [t]

theorem discount (j : ℕ) :
    limit j ≤ 1/100 * (Real.exp (-(∑ n ∈ Finset.range (j+1), cost n))/10^19) := by
  let m := 100*units j / (69*scale)+1
  have c : Real.exp (∑ n ∈ Finset.range (j+1), cost n) ≤ 2^m := by
    have t := Real.exp_le_exp.mpr (log_bound j)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at t
    exact t
  have p := Real.exp_pos (∑ n ∈ Finset.range (j+1), cost n)
  rw [limit,show bits j = 70+m by unfold bits m;omega,pow_add,Real.exp_neg]
  field_simp
  linarith only [c,show 0 < (2:ℝ)^m by positivity]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.total_fee
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.bit_bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.price
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.log_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.discount
