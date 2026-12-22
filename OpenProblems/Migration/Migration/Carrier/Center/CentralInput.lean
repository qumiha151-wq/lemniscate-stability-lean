import Migration.Carrier.LongPeriod.HighInverse

/-! # Return only the central frequencies to two variables at phase zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}

def low (η : ℝ) (N : ℤ) (f : ℤ → E) (m l : ℤ) : E :=
  if |waveNo N m| < η then f (m + N*l) else 0

theorem centered_of_lt (u : η ≤ 1/2) (q : |waveNo N m| < η) :
    Centered N m := by
  obtain ⟨v,w⟩ := abs_lt.mp (q.trans_le u)
  exact ⟨v.le,w⟩

theorem slow_zero (N q l : ℤ) : slow N 0 q l = q-N*l := by rw [slow,sub_zero]

theorem low_at (p : 0 < N) (u : η ≤ 1/2) (f : ℤ → E) (q l : ℤ) :
    low η N f (slow N 0 q l) l =
      if l = nearest N q then f q - high N η f q else 0 := by
  rw [slow_zero,low,sub_add_cancel,high]
  by_cases e : l = nearest N q
  · rw [e,if_pos rfl,← residueNo]
    by_cases k : |waveNo N (residueNo N q)| < η
    · rw [if_pos k,if_neg (not_le.mpr k),sub_zero]
    rw [if_neg k,if_pos (le_of_not_gt k),sub_self]
  rw [if_neg e,if_neg]
  intro v
  have t := (centered_of_lt u v).nearest p l
  rw [sub_add_cancel] at t
  exact e t.symm

theorem low_high (p : 0 < N) (u : η ≤ 1/2) (f : ℤ → E) :
    fold N 0 (low η N f) + high N η f = f := by
  funext q
  rw [Pi.add_apply,← eq_sub_iff_add_eq]
  exact ((hasSum_ite_eq (nearest N q) _).congr_fun (low_at p u f q)).tsum_eq

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.low_high
#print axioms MigrationGeometry.Carrier.Center.low_at
