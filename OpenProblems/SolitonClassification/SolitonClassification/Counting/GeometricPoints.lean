import SolitonClassification.Counting.VisitCount

/-! # Physical self-intersections, independent of the starting parameter. -/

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

def selfPoints (p : Profile) := p.X '' visits p

variable {p : Profile} {x y : ℝ}

theorem Collision.point (z : Collision p x y) : p.X x ∈ selfPoints p :=
  ⟨x,⟨y,z⟩,rfl⟩

theorem Collision.separated (z : Collision p x y) : y<x+p.c.period := by
  exact lt_of_lt_of_le z.2.1.2 (le_add_of_nonneg_left z.1.1)

theorem self_iff {z} : z ∈ selfPoints p ↔
    ∃ x y, x < y ∧ y < x+p.c.period ∧ p.X x=z ∧ p.X y=z := by
  constructor
  · rintro ⟨x,⟨y,h⟩,rfl⟩
    rcases h.2.2.1.lt_or_gt with u|u
    · exact ⟨x,y,u,h.separated,rfl,h.2.2.2.symm⟩
    · exact ⟨y,x,u,h.symm.separated,h.2.2.2.symm,rfl⟩
  · rintro ⟨x,y,u,v,rfl,e⟩
    refine ⟨rep p x,⟨rep p y,rep_mem p _,rep_mem p _,?_,?_⟩,rep_X p _⟩
    · exact fun w => u.ne (rep_injective p x ⟨le_rfl,u.trans v⟩ ⟨u.le,v⟩ w)
    · rwa [rep_X,rep_X,eq_comm]

theorem DoubleOnly.fibre (h : DoubleOnly p) {z} (a : z∈selfPoints p) :
    ∃ s t, Collision p s t ∧ Transverse p s t ∧
      ∀ x, p.X x=z ↔ rep p x=s ∨ rep p x=t := by
  obtain ⟨s,⟨t,w⟩,rfl⟩ := a
  refine ⟨s,t,w,(h w).1,?_⟩
  intro x
  rw [←rep_X p x]
  constructor
  · intro e
    by_cases i : s = rep p x
    · exact .inl i.symm
    · exact .inr ((h w).2 ⟨w.1,rep_mem p _,i,e.symm⟩).symm
  · rintro (e|e) <;> rw [e]
    exact w.2.2.2.symm

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.self_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.DoubleOnly.fibre
