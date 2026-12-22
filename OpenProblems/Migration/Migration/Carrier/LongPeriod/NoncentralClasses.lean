import Migration.Carrier.LongPeriod.Centered

/-! # A finite family of distinct noncentral residue classes on the long circle -/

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

open scoped Classical

def outer (N : ℤ) (η : ℝ) : Finset ℤ :=
  (Finset.Icc (-N) N).filter fun r => Centered N r ∧ η ≤ |waveNo N r|

abbrev Band (N : ℤ) (η : ℝ) := ↥(outer N η)

theorem band (i : Band N η) : Centered N i ∧ η ≤ |waveNo N i| :=
  (Finset.mem_filter.mp i.property).2

theorem in_outer (p : 0 < N) (a : Centered N r) (v : η ≤ |waveNo N r|) :
    r ∈ outer N η := by
  have b := a.small
  rw [waveNo,abs_div,abs_of_pos (show (0:ℝ) < N by positivity),div_le_iff₀
    (by positivity : (0:ℝ) < N),one_mul] at b
  have q : |r| ≤ N := by exact_mod_cast b
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp q),a,v⟩

def slot (t : Band N η × ℤ) : ℤ := t.1 + N*t.2

theorem slot_injective (p : 0 < N) (η : ℝ) :
    Function.Injective (slot (N := N) (η := η)) := by
  rintro ⟨i,l⟩ ⟨u,t⟩ e
  change (i:ℤ) + N*l = (u:ℤ) + N*t at e
  have j := congrArg (residueNo N) e
  rw [(band i).1.recover p,(band u).1.recover p] at j
  obtain rfl := Subtype.ext j
  exact Prod.ext rfl (mul_left_cancel₀ p.ne' (add_left_cancel e))

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.band
#print axioms MigrationGeometry.Carrier.LongPeriod.in_outer
#print axioms MigrationGeometry.Carrier.LongPeriod.slot_injective
