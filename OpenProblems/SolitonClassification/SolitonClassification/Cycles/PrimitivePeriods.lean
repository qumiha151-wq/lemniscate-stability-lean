import SolitonClassification.Cycles.UnitSupport

/-! # Simple zeros, coprimality and exact rotation order without any mirror hypothesis -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

structure Periods (N M : ℕ) (p : Profile) : Prop extends Mirror.Counted N M p where
  positive : 0<M
  prime : Nat.Coprime N M
  simple : ∀ x, p.c.k x=0 → p.c.v x≠0
  zeros : ∀ s, (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).Finite ∧
    (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).ncard=2*M
  support : ∃ L d, LeastData p L N M d

theorem primitive_periods {δ : ℝ} (i : 0<δ) {N : ℕ} (j : 0<N) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → First p →
      |p.rotation|=N*(2*π) → ∃ M, Periods N M p := by
  obtain ⟨S,s⟩ := high_chart i
  obtain ⟨T,t⟩ := exact_index i j
  refine ⟨max S T,fun p b v f w => ?_⟩
  obtain ⟨g⟩ := s p (le_of_max_le_left b) v
  obtain ⟨M,x,c,z⟩ := count_exists g w
  obtain ⟨L,d,h⟩ := index_exists p
  have y := least_data h j f c g (fun a => t p (le_of_max_le_right b) v a M c L d h)
  exact ⟨M,c,x,y.prime,fun _ => simple_zeros i v,z,L,d,y⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.primitive_periods
