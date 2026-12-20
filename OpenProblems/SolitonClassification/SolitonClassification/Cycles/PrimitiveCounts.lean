import SolitonClassification.Cycles.IndexFormula

/-! # Coprime wave counts with and without a short support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem short_index {N M : ℕ} (c : Mirror.Counted N M p) (v : p.TwoRoots)
    (g : p.slow.Chart) : d=M := by
  obtain ⟨_,s⟩ := Phased.one_cycle.mp ((p.single_iff g).mpr v)
  obtain ⟨m,r⟩ := p.runs h.physical.1 g
  have j := Nat.dvd_one.mp (least_waves h r s)
  rw [base_count h c r,j,mul_one]

theorem first_coprime {N M : ℕ} (f : First p) (c : Mirror.Counted N M p)
    (b : d=M ∨ d=(2*N).gcd M) : Nat.Coprime N M := by
  have y := index_coprime h f c
  rcases b with rfl|w
  · exact y
  rw [w] at y
  have k : N.gcd M ∣ (2*N).gcd M :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left N M) 2) (Nat.gcd_dvd_right _ _)
  have v := (y.of_dvd_right k).gcd_eq_one
  rw [Nat.gcd_eq_right (Nat.gcd_dvd_left N M)] at v
  exact v

omit h in
theorem support_parity {N M : ℕ} (v : Nat.Coprime N M) :
    (2*N).gcd M=Mirror.copies M := by
  rw [v.gcd_mul_right_cancel,Mirror.copies]
  split
  next h => exact Nat.gcd_eq_left (even_iff_two_dvd.mp h)
  next h => exact (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp h)).gcd_eq_one

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.short_index
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.first_coprime
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.support_parity
