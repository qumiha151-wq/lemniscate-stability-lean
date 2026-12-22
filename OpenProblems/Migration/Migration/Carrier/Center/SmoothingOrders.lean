import Migration.Carrier.Center.TaperChange

/-! # Each excess physical derivative yields one power of the central width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
namespace Scales
variable (s : Scales N R η)
include s

theorem derivative {l' : ℕ} (d : j+k ≤ l') (m : ℤ) :
    weight N m ^ j * |waveNo N m| ^ k * taper R l' m ≤ η^k := by
  have a := pow_le_pow_left₀ (weight_pos N m).le (s.ratio m) j
  have b := pow_le_pow_left₀ (abs_nonneg _) (s.pay m) k
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul a b (pow_nonneg (abs_nonneg _) _) (pow_pos (weight_pos _ _) _).le)
    (taper_pos ..).le).trans
  rw [mul_pow,mul_left_comm (weight R m ^ j) (η^k),← pow_add,mul_assoc]
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (weight_one R m) d)
    (taper_pos R l' m).le
  rw [pay_cancel] at e
  exact mul_le_of_le_one_right (pow_pos s.positive _).le e

theorem phase_error (d : j+4 ≤ k) (m : ℤ) :
    weight N m ^ j * changeCost (waveNo N m) * taper R k m ≤ η := by
  have a := pow_le_pow_left₀ (weight_pos N m).le (s.ratio m) j
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul a (s.variation m) (change_nn _) (pow_pos (weight_pos _ _) _).le)
    (taper_pos ..).le).trans
  rw [mul_left_comm _ η,← pow_add,mul_assoc]
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (weight_one R m) d)
    (taper_pos R k m).le
  rw [pay_cancel] at e
  exact mul_le_of_le_one_right s.positive.le e

end Scales

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.Scales.derivative
#print axioms MigrationGeometry.Carrier.Center.Scales.phase_error
