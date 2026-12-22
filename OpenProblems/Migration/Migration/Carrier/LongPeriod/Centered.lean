import Migration.Carrier.LongPeriod.Noncentral

/-! # Unique centered representative of a physical frequency even at half-integers -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}

def nearest (N q : ℤ) : ℤ := ⌊waveNo N q + 1/2⌋

def residueNo (N q : ℤ) := q - N * nearest N q

def Centered (N r : ℤ) := -(1/2) ≤ waveNo N r ∧ waveNo N r < 1/2

theorem centered (p : 0 < N) (q : ℤ) : Centered N (residueNo N q) := by
  have u : ⌊waveNo N q + 1/2⌋ = nearest N q := rfl
  obtain ⟨a,b⟩ := Int.floor_eq_iff.mp u
  rw [Centered,residueNo,waveNo_sub,waveNo_mul p]
  constructor <;> linarith

theorem Centered.bound (a : Centered N r) : |waveNo N r| ≤ 1/2 :=
  abs_le.mpr ⟨a.1,a.2.le⟩

theorem Centered.small (a : Centered N r) : |waveNo N r| ≤ 1 :=
  a.bound.trans (by norm_num)

theorem Centered.nearest (a : Centered N r) (p : 0 < N) (l : ℤ) :
    nearest N (r + N*l) = l := by
  apply Int.floor_eq_iff.mpr
  rw [waveNo_add,waveNo_mul p]
  constructor <;> linarith [a.1,a.2]

theorem Centered.recover (a : Centered N r) (p : 0 < N) (l : ℤ) :
    residueNo N (r + N*l) = r := by rw [residueNo,a.nearest p,add_sub_cancel_right]

theorem decompose (N q : ℤ) : residueNo N q + N * nearest N q = q := sub_add_cancel ..

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.centered
#print axioms MigrationGeometry.Carrier.LongPeriod.Centered.nearest
#print axioms MigrationGeometry.Carrier.LongPeriod.Centered.recover
