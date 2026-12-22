import Migration.Carrier.LongPeriod.WaveNumbers

/-! # Exact identification of colliding frequencies on the physical line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}

def index (N r m l : ℤ) := r + m + N*l

def slow (N r q l : ℤ) := q - r - N*l

def reindex (N r : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun t := (index N r t.1 t.2, t.2)
  invFun t := (slow N r t.1 t.2, t.2)
  left_inv := by rintro ⟨m,l⟩; simp [index,slow]; ring
  right_inv := by rintro ⟨q,l⟩; simp [index,slow]; ring

theorem index_slow (N r q l : ℤ) : index N r (slow N r q l) l = q := by
  unfold index slow
  ring

theorem slow_index (N r m l : ℤ) : slow N r (index N r m l) l = m := by
  unfold index slow
  ring

theorem physical_index (p : 0 < N) (r m l : ℤ) :
    waveNo N (index N r m l) = l + (waveNo N r + waveNo N m) := by
  rw [index,waveNo_add,waveNo_add,waveNo_mul p,add_comm]

theorem physical_slow (p : 0 < N) (r q l : ℤ) :
    waveNo N q = l + (waveNo N r + waveNo N (slow N r q l)) := by
  simpa only [index_slow] using physical_index p r (slow N r q l) l

theorem fold_weight (p : 0 < N) (a : |waveNo N r| ≤ 1) (m l : ℤ) :
    weight N (index N r m l) ≤ 2 * wt m * wt l := by
  apply (weight_add ..).trans
  have u : weight N r ≤ 2 := by unfold weight; linarith
  have v := (weight_add N r m).trans (mul_le_mul u (weight_le p m)
    (weight_pos N m).le (by norm_num))
  have e : weight N (N*l) = wt l := by rw [weight,waveNo_mul p]; rfl
  rw [e]
  exact mul_le_mul_of_nonneg_right v (wt_pos _).le

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.reindex
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_index
#print axioms MigrationGeometry.Carrier.LongPeriod.fold_weight
