import SolitonClassification.Counting.FiniteOffsets

/-! # The first complete wave at or after a prescribed turn -/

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

def advance (N M k : ℕ) := if k=0 then 0 else k*M/N+1
def residue (N M k : ℕ) := if k=0 then 0 else N-(k*M%N)

@[simp] theorem zero_advance (N M : ℕ) : advance N M 0=0 := by simp [advance]
@[simp] theorem zero_residue (N M : ℕ) : residue N M 0=0 := by simp [residue]

theorem exact_advance (N M k : ℕ) (p : 0<N) :
    N*advance N M k=k*M+residue N M k := by
  by_cases e : k=0
  · simp [e]
  rw [advance,residue,if_neg e,if_neg e,Nat.mul_add,Nat.mul_one]
  have v := Nat.mod_lt (k*M) p
  have m := Nat.div_add_mod (k*M) N
  omega

variable {N M k j : ℕ}

theorem residue_bounds (i : 0<k) (u : k<N) (b : Nat.Coprime N M) :
    0<residue N M k ∧ residue N M k<N := by
  have v := Nat.mod_lt (k*M) (i.trans u)
  have h : k*M%N≠0 := by
    intro y
    exact (Nat.not_dvd_of_pos_of_lt i u) (b.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero y))
  rw [residue,if_neg i.ne']
  omega

theorem residue_lt (u : k<N) (b : Nat.Coprime N M) : residue N M k<N := by
  rcases Nat.eq_zero_or_pos k with rfl|i
  · simpa using u
  exact (residue_bounds i u b).2

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.exact_advance
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.residue_bounds
