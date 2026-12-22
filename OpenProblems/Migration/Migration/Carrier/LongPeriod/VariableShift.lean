import Migration.Carrier.LongPeriod.PhaseDifference

/-! # Smallness of the shift at the physical scale without truncating slow frequencies -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {z w ξ τ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℤ → E}

theorem change_le (p : 0 < N) (m : ℤ) :
    changeCost (waveNo N m) ≤ (N:ℝ)⁻¹ * wt m ^ 4 := by
  have e : |waveNo N m| ≤ (N:ℝ)⁻¹ * wt m := by
    rw [waveNo,abs_div,abs_of_pos (show (0:ℝ) < N by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul e (pow_le_pow_left₀ (weight_pos N m).le (weight_le p m) _)
    (by positivity) (mul_nonneg (by positivity) (wt_pos _).le)

theorem shift_bound (p : 0 < N) (u : |ξ| ≤ 1) (m : ℤ) (s : OrderSum wt (j+3) f) :
    OrderSum wt j (Frozen.jacobi (ξ+waveNo N m) f - Frozen.jacobi ξ f) ∧
    orderNorm wt j (Frozen.jacobi (ξ+waveNo N m) f - Frozen.jacobi ξ f) ≤
      (N:ℝ)⁻¹ * mom shiftKernel j * wt m ^ 4 * orderNorm wt (j+3) f := by
  obtain ⟨v,t⟩ := diff_bound u (waveNo N m) s
  rw [mul_right_comm (N:ℝ)⁻¹]
  exact ⟨v,t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (change_le p m) (shift_major _).nonneg)
    (norm_nn (fun i => (wt_pos i).le) _ _))⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.change_le
#print axioms MigrationGeometry.Carrier.LongPeriod.shift_bound
