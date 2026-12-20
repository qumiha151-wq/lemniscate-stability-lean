import SolitonClassification.Counting.DistinctLabels

/-! # A half-open partition of the second parameter by nearest turns -/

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

def stride (N M : ℕ) := waves M/N
def slip (N M k : ℕ) := waves (advance N M k)-k*stride N M
def strip (N M k : ℕ) := Ioc (slip N M k-stride N M/2) (slip N M k+stride N M/2)
def slot (N M k : ℕ) := Ico (k*stride N M-stride N M/2) (k*stride N M+stride N M/2)

theorem slot_iff (N M k : ℕ) (y : ℝ) :
    waves (advance N M k)-y∈slot N M k ↔ y∈strip N M k := by
  rw [slot,strip,mem_Ico,mem_Ioc,slip]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem slip_eq {N : ℕ} (i : 0<N) (M k : ℕ) :
    slip N M k=residue N M k/(N:ℝ)*cycle := by
  have h : (N:ℝ)*advance N M k=(k:ℝ)*M+residue N M k := by exact_mod_cast exact_advance N M k i
  have j : 0<(N:ℝ) := by exact_mod_cast i
  rw [slip,stride,waves,waves]
  field_simp
  linear_combination cycle*h

theorem slip_bound {N M k : ℕ} (b : Nat.Coprime N M) (u : k<N) :
    slip N M k∈Ico 0 cycle := by
  have i : 0<N := by omega
  have j : 0<(N:ℝ) := by exact_mod_cast i
  have h := cycle_pos
  rw [slip_eq i]
  refine ⟨by positivity,?_⟩
  exact mul_lt_of_lt_one_left h ((div_lt_one j).mpr (by exact_mod_cast residue_lt u b))

theorem strip_inside (N M k : ℕ) {y : ℝ} (h : y∈strip N M k) :
    |slip N M k-y|≤stride N M/2 := by
  rcases h with ⟨l,r⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.slot_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.slip_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.slip_bound
