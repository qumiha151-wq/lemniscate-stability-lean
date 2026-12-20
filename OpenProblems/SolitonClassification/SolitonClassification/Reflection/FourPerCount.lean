import SolitonClassification.Reflection.ReturnedProfiles

/-! # High-stress expanders with one turn and exactly four inflections per count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem four_per_count (B : ℝ) : ∀ᶠ j : ℕ in atTop,
    ∃ p : Profile, B<p.H ∧ Returned p j 1 2 ∧
      ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=4*j := by
  obtain ⟨P,v,e⟩ := half_family
  filter_upwards [v.high B,e] with j t h
  have k : RationalTurn (P j).turn 1 2 := by rw [h];exact half_turn
  obtain ⟨b,r⟩ := t k
  refine ⟨_,b,r,fun s => ?_⟩
  rw [r.counts];ring

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.four_per_count
