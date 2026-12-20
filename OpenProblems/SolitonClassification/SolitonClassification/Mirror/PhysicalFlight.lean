import SolitonClassification.Mirror.PhysicalHits

/-! # From any counted positive mirror mark to an exact root at index M -/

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

def RootAt (σ : ℝ) (N M : ℕ) (p : Profile) (x : ℝ) :=
  ∃ z, Closes σ (2*N) M (σ*markRatio p x) (markTime p x M) z

theorem physical_flight {δ : ℝ} (d : 0<δ) :
    ∃ B, ∀ {N M : ℕ} {p : Profile}, B≤p.H → δ≤p.minimumStress → Counted N M p →
      ∀ {x : ℝ}, Origin p x → ∀ {σ : ℝ}, Sign σ → p.rotation=σ*N*(2*π) →
      0<M ∧ RootAt σ N M p x := by
  obtain ⟨S,f⟩ := high_chart d
  obtain ⟨T,t⟩ := safe_observed d
  refine ⟨max S T,?_⟩
  intro N M p b v c x o σ i r
  obtain ⟨u,w⟩ := max_le_iff.mp b
  obtain ⟨g⟩ := f p u v
  have m : 0<M := (c.runs g).positive
  exact ⟨m,observed g x M,o.closes m (t p w v o g m) c i r⟩

theorem Counted.signed {N M : ℕ} {p : Profile} (c : Counted N M p) :
    ∃ σ, Sign σ ∧ p.rotation=σ*N*(2*π) := by
  rcases eq_or_eq_neg_of_abs_eq c.winding with h|h
  · exact ⟨1,.inl rfl,by rw [h,one_mul]⟩
  exact ⟨-1,.inr rfl,by rw [h];ring⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.physical_flight
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Counted.signed
