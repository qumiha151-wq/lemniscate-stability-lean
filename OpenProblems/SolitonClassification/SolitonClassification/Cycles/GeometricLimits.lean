import SolitonClassification.Cycles.TwoOutlines

/-! # Exactly three classes with one circular and two equal elliptic limits -/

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
structure ThreeLimits (A δ ε : ℝ) (N M : ℕ) (p q r : Profile) : Prop
    extends Classified (A^2) δ ε N M p q r where
  all : shapesAtScale A δ N M={similarityClass p,similarityClass q,similarityClass r}
  cardinality : (shapesAtScale A δ N M).ncard=3
  limit : Fit 1 ε N p ∧ Fit target ε N q ∧ Fit target ε N r

theorem three_limits {δ : ℝ} (d : 0<δ) (e : δ<target^2) {N : ℕ} (j : 0<N) :
    ∃ A₀ : ℝ, 0<A₀ ∧ ∀ A≥A₀, ∀ ε : ℝ, 0<ε → ∀ᶠ M in atTop, Nat.Coprime N M →
      ∃ p q r, ThreeLimits A δ ε N M p q r := by
  obtain ⟨R,h⟩ := fit_by_count d j
  obtain ⟨S,k⟩ := mirror_classification d e j
  refine ⟨√(max 1 (max R S)),Real.sqrt_pos.mpr (lt_max_of_lt_left one_pos),?_⟩
  intro A a ε i
  have b := (Real.sqrt_nonneg _).trans a
  have y := le_of_max_le_right (Real.sqrt_le_iff.mp a).2
  filter_upwards [k (A^2) (le_of_max_le_right y) i,h ε i] with M t v c
  obtain ⟨p,q,r,x⟩ := t c
  have z := x.toTriple.exact x.covers
  rw [←square_scale b] at z
  exact ⟨p,q,r,x,z.1,z.2,Fit.apply_member x.toTriple
    (fun u m => v u ((le_of_max_le_left y).trans m))⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.three_limits
