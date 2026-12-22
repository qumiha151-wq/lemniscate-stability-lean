import Migration.Carrier.Center.WeightRatio

/-! # The commutator multiplier is small even in the fully weighted output norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}

theorem taper_change (p : 0 < R) (k : ℕ) (n m : ℤ) :
    weight R n ^ k * |taper R k m - taper R k n| ≤
      k * (R:ℝ)⁻¹ * wt (n-m) ^ k := by
  have v := ratio_power (div_nonneg (weight_pos R n).le (weight_pos R m).le)
    (ratio_size p n m) (wt_one _) (by positivity) (ratio_step p n m) k
  rw [← abs_of_pos (pow_pos (weight_pos R n) k),← abs_mul,mul_sub,pay_cancel]
  rw [div_pow,div_eq_mul_inv] at v
  exact v

namespace Scales
variable (s : Scales N R η)
include s

theorem commutator (d : j ≤ k) (n m : ℤ) :
    weight N n ^ j * |taper R k m - taper R k n| ≤
      k * η * wt (n-m) ^ k := by
  have a := (pow_le_pow_left₀ (weight_pos N n).le (s.ratio n) j).trans
    (pow_le_pow_right₀ (weight_one R n) d)
  exact (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans
    ((taper_change s.radius k n m).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.inv (by positivity)) (pow_pos (wt_pos _) _).le))

theorem neutral (d : j ≤ k) (n : ℤ) :
    weight N n ^ j * taper R k n ≤ 1 := by
  rw [← pay_cancel R k n]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (weight_pos _ _).le (s.ratio n) _).trans
      (pow_le_pow_right₀ (weight_one _ _) d)) (taper_pos ..).le

end Scales

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.taper_change
#print axioms MigrationGeometry.Carrier.Center.Scales.commutator
#print axioms MigrationGeometry.Carrier.Center.Scales.neutral
