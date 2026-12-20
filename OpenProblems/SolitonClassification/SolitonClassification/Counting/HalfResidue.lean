import SolitonClassification.Counting.BandThreshold

/-! # The exceptional separation is exactly the middle return. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {N M k : ℕ}

theorem half_residue (i : 0<k) (u : k<N) (b : Nat.Coprime N M) :
    (residue N M k:ℝ)/N=1/2 ↔ 2*k=N := by
  have p : 0<N := by omega
  have d : (residue N M k:ℝ)/N=1/2 ↔ 2*residue N M k=N := by
    rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,mul_comm]
    norm_cast
  rw [d]
  refine ⟨fun h => (half_identified b u h).1,?_⟩
  intro h
  obtain ⟨a,c⟩ := residue_bounds i u b
  have e : 2*(k*M)+2*residue N M k=N*(2*advance N M k) := by
    rw [←mul_add,←exact_advance _ _ _ p,mul_left_comm]
  rw [←mul_assoc,h] at e
  have q : N ∣ 2*residue N M k :=
    (Nat.dvd_add_iff_right (dvd_mul_right N M)).mpr (by rw [e];exact dvd_mul_right N _)
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) q (by omega)

def middle (N M : ℕ) := {i : Address N M | 2*turn i=N}

theorem middle_size (i : 0<N) :
    (middle N M).ncard=2*(if Even N then M else 0) := by
  split
  next a =>
    rw [Nat.even_iff] at a
    let j : Fin (N-1) := ⟨N/2-1,by omega⟩
    have h : middle N M=(univ : Set (Fin (2*M))) ×ˢ {j} := by
      ext x
      simp only [middle,mem_ofPred_eq,mem_prod,mem_univ,true_and,mem_singleton_iff,
        Fin.ext_iff,turn,j]
      omega
    rw [h,ncard_prod,ncard_univ,Nat.card_fin,ncard_singleton,mul_one]
  next a =>
    have e : middle N M=∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x h
      apply a
      exact even_iff_two_dvd.mpr ⟨turn x,Eq.symm h⟩
    simp [e]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.half_residue
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.middle_size
