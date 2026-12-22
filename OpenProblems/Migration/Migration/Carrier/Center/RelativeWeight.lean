import Migration.Carrier.Center.CentralScales

/-! # Relate the smoothing weight to derivatives at the physical scale -/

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

theorem fraction : (R:ℝ) / N ≤ η :=
  (div_le_iff₀ (by have := s.period; positivity)).mpr s.le

theorem shift (m : ℤ) :
    |waveNo N m| ≤ η * |waveNo R m| := by
  have r : (0:ℝ) < R := by exact_mod_cast s.radius
  have n : (0:ℝ) < N := by exact_mod_cast s.period
  have e : |waveNo N m| = (R:ℝ)/N * |waveNo R m| := by
    rw [waveNo,waveNo,abs_div,abs_div,abs_of_pos r,abs_of_pos n]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right s.fraction (abs_nonneg _)

theorem ratio (m : ℤ) : weight N m ≤ weight R m :=
  add_le_add le_rfl ((s.shift m).trans
    (mul_le_of_le_one_left (abs_nonneg _) (s.small.trans (by norm_num))))

theorem pay (m : ℤ) : |waveNo N m| ≤ η * weight R m :=
  (s.shift m).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) s.positive.le)

theorem variation (m : ℤ) : changeCost (waveNo N m) ≤ η * weight R m ^ 4 := by
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul (s.pay m) (pow_le_pow_left₀ (weight_pos _ _).le (s.ratio m) 3)
    (pow_pos (weight_pos _ _) _).le (mul_nonneg s.positive.le (weight_pos _ _).le)

end Scales

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.Scales.ratio
#print axioms MigrationGeometry.Carrier.Center.Scales.variation
