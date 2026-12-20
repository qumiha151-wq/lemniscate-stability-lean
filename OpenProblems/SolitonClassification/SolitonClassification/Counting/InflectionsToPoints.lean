import SolitonClassification.Counting.CrossingTheorem

/-! # The geometric intersection count expressed in terms of any period's curvature zeros. -/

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

theorem inflections_to_points {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → First p →
      |p.rotation|=N*(2*π) → ∀ M : ℕ, ∀ a : ℝ,
        (Ico a (a+p.c.period) ∩ {x | p.c.k x=0}).ncard=2*M →
        (selfPoints p).Finite ∧ (selfPoints p).ncard=M*(N-1) ∧
        (∀ z ∈ selfPoints p, ∀ d : ℝ, ∃ s t, s≠t ∧ Transverse p s t ∧
          (Ico d (d+p.c.period) ∩ {x | p.X x=z}) = {s,t}) ∧
        (p.Simple ↔ N=1) := by
  obtain ⟨R,r⟩ := primitive_crossings i j
  refine ⟨R,fun p w x y z M a m => ?_⟩
  obtain ⟨K,h⟩ := r p w x y z
  have e := (h.zeros a).2.symm.trans m
  obtain rfl : K=M := by omega
  exact ⟨h.finite,h.exact_count,fun _ u => h.double.every u,h.simple_iff i⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.inflections_to_points
