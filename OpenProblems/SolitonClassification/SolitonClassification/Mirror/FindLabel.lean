import SolitonClassification.Mirror.SelectedRoot

/-! # A high-stress sequence cannot miss both local uniqueness neighborhoods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace LongSeries
variable {δ : ℝ} {N : ℕ} {p : ℕ → Profile} {M : ℕ → ℕ} (v : LongSeries δ N p M)
include v

theorem locates {x : ℕ → ℝ} (o : ∀ n, Origin (p n) (x n)) (j : 0<N)
    {σ : ℝ} (h : Sign σ) (r : ∀ n, (p n).rotation=σ*N*(2*π)) :
    ∃ n, Located σ N (M n) (p n) (x n) := by
  obtain ⟨φ,b,t,i,u,y⟩ := v.localizes o h r
  have f : Run σ t (2*N) (rootBranch h i j) :=
    Classical.choose_spec (construct h i (show 0<2*N by omega))
  obtain ⟨B,s⟩ := physical_flight v.pos
  obtain ⟨n,k,q,w⟩ := ((y.eventually f.only).and
    ((Metric.tendsto_nhds.mp u margin margin_pos).and
      ((v.large.comp b.tendsto_atTop).eventually (eventually_ge_atTop B)))).exists
  obtain ⟨m,z,c⟩ := s w (v.stress _) (v.counted _) (o (φ n)) h (r _)
  rw [Real.dist_eq] at q
  refine ⟨φ n,t,i,q,m,?_⟩
  intro _ _ _
  obtain ⟨a,l⟩ := k z c
  refine ⟨?_,l⟩
  change σ*(σ*markRatio _ _) = _ at a
  rw [←mul_assoc,←sq,h.sq,one_mul] at a
  exact a

end LongSeries

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.locates
