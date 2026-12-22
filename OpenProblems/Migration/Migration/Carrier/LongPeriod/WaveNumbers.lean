import Migration.Carrier.Evolution.FrozenInverse

/-! # The physical Fourier weight on a long circle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}

/-- Physical wavenumber for the period 2πN. -/
def waveNo (N q : ℤ) := (q:ℝ) / (N:ℝ)

def weight (N q : ℤ) := 1 + |waveNo N q|

theorem weight_one (N q : ℤ) : 1 ≤ weight N q :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem weight_pos (N q : ℤ) : 0 < weight N q :=
  zero_lt_one.trans_le (weight_one N q)

theorem waveNo_sub (N q r : ℤ) :
    waveNo N (q-r) = waveNo N q - waveNo N r := by
  rw [waveNo,Int.cast_sub,sub_div]
  rfl

theorem waveNo_add (N q r : ℤ) :
    waveNo N (q+r) = waveNo N q + waveNo N r := by
  rw [waveNo,Int.cast_add,add_div]
  rfl

theorem waveNo_mul (p : 0 < N) (l : ℤ) : waveNo N (N*l) = (l:ℝ) := by
  rw [waveNo,Int.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem waveNo_le (p : 0 < N) (m : ℤ) : |waveNo N m| ≤ |(m:ℝ)| := by
  rw [waveNo,abs_div,abs_of_pos (show (0:ℝ) < N by positivity)]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ N by omega))

theorem weight_le (p : 0 < N) (m : ℤ) : weight N m ≤ wt m :=
  add_le_add le_rfl (waveNo_le p m)

theorem weight_add (N q r : ℤ) : weight N (q+r) ≤ weight N q * weight N r := by
  unfold weight
  rw [waveNo_add]
  nlinarith only [abs_add_le (waveNo N q) (waveNo N r),
    mul_nonneg (abs_nonneg (waveNo N q)) (abs_nonneg (waveNo N r))]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.weight_add
#print axioms MigrationGeometry.Carrier.LongPeriod.weight_le
#print axioms MigrationGeometry.Carrier.LongPeriod.waveNo_mul
