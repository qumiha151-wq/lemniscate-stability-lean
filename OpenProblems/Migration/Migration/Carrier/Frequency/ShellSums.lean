import Migration.Carrier.Frequency.ShellWeights

/-! # Uniform summability around every pair of opposite frequencies -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

def kernel (n : ℤ) := 1 / wt n ^ 2
def tail (m n : ℤ) := 1 / shell n m ^ 2
def budget := 2 * ∑' n, kernel n

theorem kernel_nn (n : ℤ) : 0 ≤ kernel n := one_div_nonneg.mpr (sq_nonneg _)

theorem kernel_sum : Summable kernel := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (show 1 < 2 by decide))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn n),kernel]
  apply one_div_le_one_div_of_le (sq_pos_of_ne_zero p)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _

theorem budget_pos : 0 < budget :=
  mul_pos (by norm_num) (kernel_sum.tsum_pos kernel_nn 0 (by simp [kernel,wt]))

theorem tail_nn (m n : ℤ) : 0 ≤ tail m n := one_div_nonneg.mpr (sq_nonneg _)

theorem tail_le (m n : ℤ) : tail m n ≤ kernel (n-|m|) + kernel (n+|m|) := by
  rcases le_total 0 n with h | h
  · rw [tail,shell,abs_of_nonneg h]
    exact le_add_of_nonneg_right (kernel_nn _)
  rw [tail,shell,abs_of_nonpos h,show -n - |m| = -(n+|m|) by abel,wt_neg]
  exact le_add_of_nonneg_left (kernel_nn _)

theorem tail_total (m : ℤ) : Summable (tail m) ∧ (∑' n, tail m n) ≤ budget := by
  have a : Summable (fun n => kernel (n-|m|)) := ((Equiv.subRight |m|).summable_iff (f := kernel)).mpr kernel_sum
  have b : Summable (fun n => kernel (n+|m|)) := ((Equiv.addRight |m|).summable_iff (f := kernel)).mpr kernel_sum
  have j := (a.add b).of_nonneg_of_le (tail_nn m) (tail_le m)
  refine ⟨j,(j.tsum_le_tsum (tail_le m) (a.add b)).trans ?_⟩
  rw [a.tsum_add b,budget,two_mul]
  exact le_of_eq (congrArg₂ (· + ·) ((Equiv.subRight |m|).tsum_eq kernel)
    ((Equiv.addRight |m|).tsum_eq kernel))

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.kernel_sum
#print axioms MigrationGeometry.Carrier.Frequency.tail_le
#print axioms MigrationGeometry.Carrier.Frequency.tail_total
