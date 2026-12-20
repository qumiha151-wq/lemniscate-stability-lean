import SolitonClassification.Counting.TwoVisits

/-! # Any physical half-open period has the same two transverse preimages. -/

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

variable {p : Profile}

theorem DoubleOnly.every (h : DoubleOnly p) {z} (a : z∈selfPoints p) (d : ℝ) :
    ∃ s t, s≠t ∧ Transverse p s t ∧
      (Ico d (d+p.c.period) ∩ {x | p.X x=z}) = {s,t} := by
  obtain ⟨s,t,w,b,f⟩ := h.fibre a
  let r := toIcoMod p.c.period_pos d
  have e : ∀ u, rep p (r u)=rep p u :=
    fun u => toIcoMod_toIcoMod p.c.period_pos 0 d u
  have v : rep p (r s)=s := (e s).trans (rep_fixed w.1)
  have y : rep p (r t)=t := (e t).trans (rep_fixed w.2.1)
  have i : ∀ u, r u ∈ Ico d (d+p.c.period) := toIcoMod_mem_Ico p.c.period_pos d
  refine ⟨r s,r t,?_,?_,?_⟩
  · exact fun g => w.2.2.1 (v.symm.trans ((congrArg _ g).trans y))
  · have u : Transverse p (rep p (r s)) (rep p (r t)) := by rwa [v,y]
    rwa [Transverse,rep_T,rep_T] at u
  · ext u
    simp only [mem_inter_iff,mem_ofPred_eq,f,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨j,k|k⟩
      · exact .inl (rep_injective p d j (i s) (k.trans v.symm))
      · exact .inr (rep_injective p d j (i t) (k.trans y.symm))
    · rintro (rfl|rfl)
      · exact ⟨i s,.inl v⟩
      · exact ⟨i t,.inr y⟩

theorem simple_iff_empty : p.Simple ↔ selfPoints p=∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro z w
    obtain ⟨s,t,i,j,rfl,e⟩ := self_iff.mp w
    exact h s t i j e
  · intro h s t u v e
    have a : p.X s∈selfPoints p := self_iff.mpr ⟨s,t,u,v,rfl,e⟩
    rw [h] at a
    exact a

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.DoubleOnly.every
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.simple_iff_empty
