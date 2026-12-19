import SolitonClassification.Limits.FiniteVisits

/-! # A half-open list of all visits to the center on a live arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def visits (Y W : ℝ → ℂ) (s t : ℝ) := Ico s t ∩ centers Y W

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem visits_finite (l : s≤t) (v : ∀ x∈Icc s t, 0<reach Y W x) :
    (visits Y W s t).Finite := by
  apply (a.finite_meeting l v).subset
  exact fun _ i => ⟨i.2,i.1.1.trans (inside i.2).2.le,((inside i.2).1.trans i.1.2).le⟩

theorem visit_sum (h : c∈centers Y W) (k : d∈centers Y W)
    (l : c<d) (v : ∀ x∈Icc c d, 0<reach Y W x) :
    ∃ z : (visits Y W c d).Finite,
      axis W d=(-1:ℂ)^(visits Y W c d).ncard*axis W c ∧
      variationOnFromTo (reach Y W) univ c d =
        D*∑ x∈z.toFinset, jump Y W x := by
  let z := a.visits_finite l.le v
  let K := z.toFinset.erase c
  have i : c∈z.toFinset := z.mem_toFinset.mpr ⟨⟨le_rfl,l⟩,h⟩
  have m : c∉K := Finset.notMem_erase _ _
  have f (x : ℝ) : x∈K ↔ x∈Ioo c d ∧ x∈centers Y W := by
    rw [show K=z.toFinset.erase c from rfl,Finset.mem_erase,z.mem_toFinset]
    exact ⟨fun p => ⟨⟨p.2.1.1.lt_of_ne (Ne.symm p.1),p.2.1.2⟩,p.2.2⟩,
      fun p => ⟨p.1.1.ne',⟨p.1.1.le,p.1.2⟩,p.2⟩⟩
  have e : z.toFinset=insert c K := (Finset.insert_erase i).symm
  refine ⟨z,?_⟩
  rw [ncard_eq_toFinset_card _ z,e,Finset.card_insert_of_notMem m,Finset.sum_insert m]
  exact a.finite_steps K h k l v f

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.visit_sum
