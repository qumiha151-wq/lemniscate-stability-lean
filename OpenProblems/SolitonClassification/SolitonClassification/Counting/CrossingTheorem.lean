import SolitonClassification.Counting.EveryPeriod
import SolitonClassification.Counting.GridThreshold

/-! # For fixed absolute index N, 2M inflections give M(N−1) transverse double points. -/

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

structure CrossingCount (N M : ℕ) (p : Profile) : Prop extends Periods N M p where
  double : DoubleOnly p
  finite : (selfPoints p).Finite
  exact_count : (selfPoints p).ncard=M*(N-1)

theorem Grid.count {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d : ℝ}
    (h : Grid g d N M) (i : 0<N) (v : Periods N M p) : CrossingCount N M p := by
  have w := h.double_only i (v.toCounted.runs g) v.prime
  obtain ⟨a,b⟩ := h.visit_count i (v.toCounted.runs g) v.prime
  refine ⟨v,w,a.image _,Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
  rw [←w.twice a,b,mul_assoc]

theorem primitive_crossings {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → First p →
      |p.rotation|=N*(2*π) → ∃ M, CrossingCount N M p := by
  obtain ⟨R,r⟩ := primitive_grid i j
  refine ⟨R,fun p x y z w => ?_⟩
  obtain ⟨M,v,g,_,h⟩ := r p x y z w
  exact ⟨M,h.count i v⟩

theorem CrossingCount.simple_iff {N M : ℕ} {p : Profile}
    (h : CrossingCount N M p) (i : 0<N) : p.Simple ↔ N=1 := by
  rw [simple_iff_empty,←Set.ncard_eq_zero h.finite,h.exact_count,mul_eq_zero]
  have := h.positive
  omega

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.primitive_crossings
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.CrossingCount.simple_iff
