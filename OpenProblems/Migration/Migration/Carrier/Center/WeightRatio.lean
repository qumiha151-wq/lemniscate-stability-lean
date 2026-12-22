import Migration.Carrier.Center.CentralRescaling

/-! # Relative displacement of polynomial weights under a frequency translation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}

theorem ratio_size (p : 0 < R) (n m : ℤ) : weight R n / weight R m ≤ wt (n-m) := by
  rw [div_le_iff₀ (weight_pos _ _)]
  exact (by simpa using weight_add R (n-m) m :
    weight R n ≤ weight R (n-m) * weight R m).trans
    (mul_le_mul_of_nonneg_right (weight_le p _) (weight_pos _ _).le)

theorem ratio_step (p : 0 < R) (n m : ℤ) :
    |weight R n / weight R m - 1| ≤ (R:ℝ)⁻¹ * wt (n-m) := by
  rw [div_sub_one (weight_pos _ _).ne',abs_div,abs_of_pos (weight_pos _ _)]
  apply (div_le_self (abs_nonneg _) (weight_one _ _)).trans
  rw [weight,weight,add_sub_add_left_eq_sub]
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [← waveNo_sub,waveNo,abs_div,abs_of_pos (show (0:ℝ) < R by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem ratio_power {a w ε : ℝ} (h : 0 ≤ a) (u : a ≤ w) (p : 1 ≤ w)
    (q : 0 ≤ ε) (d : |a-1| ≤ ε*w) (k : ℕ) :
    |a^k-1| ≤ k * ε * w^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a^(k+1)-1 = (a^k-1) + a^k*(a-1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg h k)]
    have h' : 0 < w := zero_lt_one.trans_le p
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (Nat.le_succ k))
      (show 0 ≤ (k:ℝ)*ε by positivity)
    have v := mul_le_mul (pow_le_pow_left₀ h u k) d (abs_nonneg _) (by positivity)
    exact (add_le_add (ih.trans t) v).trans_eq (by simp only [pow_succ,Nat.cast_succ]; ring)

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.ratio_power
#print axioms MigrationGeometry.Carrier.Center.ratio_step
#print axioms MigrationGeometry.Carrier.Center.ratio_size
