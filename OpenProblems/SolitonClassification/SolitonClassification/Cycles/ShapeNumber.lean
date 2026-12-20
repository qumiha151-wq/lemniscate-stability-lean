import SolitonClassification.Cycles.PrimitivePeriods

/-! # The primitive period law and the complete mirror count at a common threshold -/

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

theorem count_unique {N M K : ℕ} {p : Profile} (u : Mirror.Counted N M p)
    (b : Mirror.Counted N K p) : M=K := by
  have h := (u.count 0).symm.trans (b.count 0)
  omega

theorem shape_number {δ : ℝ} (i : 0<δ) (e : δ<target^2) {N : ℕ} (j : 0<N) :
    ∃ A₀ : ℝ, 0<A₀ ∧ ∀ A≥A₀,
      (∀ p : Profile, A≤p.A → δ≤p.minimumStress → First p → |p.rotation|=N*(2*π) →
        ∃ M, Periods N M p) ∧
      (∀ M, ¬Nat.Coprime N M → shapesAtScale A δ N M=∅) ∧
      ∀ᶠ M in atTop, (shapesAtScale A δ N M).ncard=if Nat.Coprime N M then 3 else 0 := by
  obtain ⟨R,r⟩ := primitive_periods i j
  obtain ⟨S,k,s⟩ := exactly_three j i e
  refine ⟨max S (√R),lt_max_of_lt_left k,fun A b => ?_⟩
  have t (p : Profile) (u : A≤p.A) := r p (show R≤p.H by
    rw [←p.A_sq];exact (Real.sqrt_le_iff.mp ((le_of_max_le_right b).trans u)).2)
  have z (M : ℕ) (c : ¬Nat.Coprime N M) : shapesAtScale A δ N M=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨p,⟨v,f,h,l,_⟩,rfl⟩
    obtain ⟨q,a⟩ := t p h l f v.winding
    exact c ((count_unique a.toCounted v) ▸ a.prime)
  refine ⟨t,z,?_⟩
  filter_upwards [s A (le_of_max_le_left b)] with M y
  split
  next h => exact y h
  next h => rw [z M h,Set.ncard_empty]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.shape_number
