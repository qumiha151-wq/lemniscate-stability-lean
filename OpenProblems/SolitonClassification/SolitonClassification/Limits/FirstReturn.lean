import SolitonClassification.Limits.MatchedTurn

/-! # The physical two-zero return and its expression in the signed branch -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def Returns (p : Profile) (t : ℝ) :=
  ∃ v, p.SupportLap v ∧ (p.zerosOn 0 v (crossings p.c.k)).ncard=2 ∧ p.totalTurn v=t

theorem returns_iff (p : Profile) : (∃ t, Returns p t) ↔ p.TwoRoots := by
  constructor
  · rintro ⟨_,v,i,j,_⟩
    exact ⟨v,i,j⟩
  rintro ⟨v,i,j⟩
  exact ⟨_,v,i,j,rfl⟩

theorem Returns.runs {p : Profile} {t : ℝ} (h : Returns p t) (g : p.slow.Chart) :
    ∃ v, p.Runs g v 1 ∧ p.totalTurn v=t := by
  obtain ⟨v,i,j,rfl⟩ := h
  obtain ⟨k,a⟩ := p.runs i g
  have m := (a.counted Subset.rfl (fun _ u => u.1) 0).2
  rw [zero_add,j] at m
  have l : k=1 := by omega
  subst k
  exact ⟨v,a,rfl⟩

theorem Fitted.returns {p : Profile} {g : p.slow.Chart} {r : ArcData}
    (a : Fitted g r) {t : ℝ} (b : Returns p t) : t=r.turn := by
  obtain ⟨v,i,rfl⟩ := b.runs g
  exact a.turn i

theorem Returns.unique {p : Profile} {s t : ℝ} (h : Returns p s) (k : Returns p t)
    (g : p.slow.Chart) : s=t := by
  obtain ⟨v,i,rfl⟩ := h.runs g
  obtain ⟨w,j,rfl⟩ := k.runs g
  have e : v=w := add_left_cancel ((i.translate 0).symm.trans (j.translate 0))
  rw [e]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.returns
#print axioms ClosedSimilarity.Limits.Branch.Returns.unique
