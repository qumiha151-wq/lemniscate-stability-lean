import SolitonClassification.Counting.PhysicalPair

/-! # Every collision has a nonzero turn address -/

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

variable {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d : ℝ}
    (h : Grid g d N M)
include h

theorem Grid.cover (b : 0<N) (v : p.Runs g p.length M) {s t : ℝ} (z : Collision p s t) :
    ∃ i : Address N M, Encodes g d i s t := by
  obtain ⟨j,x,w,rfl⟩ := first_cover g v d z.1
  obtain ⟨k,y,u,rfl⟩ := other_cover g v b (rowStart p d j) z.2.1
  have a : RowHit g (rowStart p d j) N M k x y := by
    refine ⟨w,u,?_⟩
    have e := z.2.2.2
    rw [firstParam,otherParam,parameter,parameter,rep_X,rep_X] at e
    exact e
  have i : (k:ℕ)≠0 := by
    intro f
    have q := (h j j.isLt k k.isLt).1 f _ _ a
    apply z.2.2.1
    rw [f,diagonal_point g q,firstParam]
  let l : Fin (N-1) := ⟨(k:ℕ)-1,by omega⟩
  have q : turn ((j,l) : Address N M)=k := by
    change ((k:ℕ)-1)+1=_
    omega
  exact ⟨(j,l),x,y,by rw [q];exact a,rfl,by rw [q]⟩

theorem Grid.single (i : Address N M) :
    Single N (residue N M (turn i)) (RowHit g (rowStart p d i.1) N M (turn i))
      (RowAngle g (rowStart p d i.1) N M (turn i)) :=
  (h i.1 i.1.isLt (turn i) (turn_index i).2).2 (turn_index i).1

theorem Grid.realized (i : Address N M) : ∃ s t, Encodes g d i s t := by
  obtain ⟨x,y,e,_⟩ := h.single i
  exact ⟨_,_,x,y,e,rfl,rfl⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.cover
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.realized
