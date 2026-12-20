import SolitonClassification.Counting.SecondParameter

/-! # Identify distinct parameters on the original curve and encode their strip -/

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

def Collision (p : Profile) (s t : ℝ) := s∈domain p ∧ t∈domain p ∧ s≠t ∧ p.X s=p.X t
def visits (p : Profile) := {s | ∃ t, Collision p s t}

theorem Collision.symm {p : Profile} {s t : ℝ} (h : Collision p s t) : Collision p t s :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

abbrev Address (N M : ℕ) := Fin (2*M) × Fin (N-1)
def turn {N M : ℕ} (i : Address N M) : ℕ := i.2.val+1

theorem turn_index {N M : ℕ} (i : Address N M) : 0<turn i ∧ turn i<N := by
  unfold turn
  have := i.2.isLt
  omega

variable {p : Profile} (g : p.slow.Chart) {N M : ℕ}

def Encodes (d : ℝ) (i : Address N M) (s t : ℝ) :=
  ∃ x y, RowHit g (rowStart p d i.1) N M (turn i) x y ∧
    firstParam g d i.1 x=s ∧ otherParam g (rowStart p d i.1) N M (turn i) y=t

theorem hit_value {d x y : ℝ} {j k : ℕ}
    (h : RowHit g (rowStart p d j) N M k x y)
    (w : RowAngle g (rowStart p d j) N M k x y) :
    Collision p (firstParam g d j x) (otherParam g (rowStart p d j) N M k y) ∧
    Transverse p (firstParam g d j x) (otherParam g (rowStart p d j) N M k y) := by
  unfold firstParam otherParam parameter
  refine ⟨⟨rep_mem p _,rep_mem p _,transverse_distinct w,?_⟩,?_⟩
  · rw [rep_X,rep_X]
    exact h.2.2
  · rw [Transverse,rep_T,rep_T]
    exact w

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.hit_value
