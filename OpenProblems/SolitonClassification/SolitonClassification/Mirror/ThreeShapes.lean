import SolitonClassification.Mirror.MirrorClassification

/-! # Cardinality three in the square-root stress normalization -/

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

def shapesAtScale (A δ : ℝ) (N M : ℕ) :=
  similarityClass '' {p | Counted N M p ∧ First p ∧ A≤p.A ∧ δ≤p.minimumStress ∧ HasMirror p}

theorem square_scale {A : ℝ} (i : 0≤A) (δ : ℝ) (N M : ℕ) :
    shapesAtScale A δ N M=shapes (A^2) δ N M := by
  apply congrArg (Set.image similarityClass)
  ext p
  have c : A≤p.A ↔ A^2≤p.H := by
    rw [←p.A_sq]
    exact (sq_le_sq₀ i p.Ap.le).symm
  change Counted N M p ∧ First p ∧ A≤p.A ∧ δ≤p.minimumStress ∧ HasMirror p ↔ _
  rw [c]
  exact ⟨fun ⟨a,b,d,e,f⟩ => ⟨a,b,d,e,f⟩,fun v =>
    ⟨v.toCounted,v.first,v.high,v.stress,v.mirror⟩⟩

theorem exactly_three {N : ℕ} (j : 0<N) {δ : ℝ} (d : 0<δ) (e : δ<target^2) :
    ∃ A₀ : ℝ, 0<A₀ ∧ ∀ A≥A₀, ∀ᶠ M in atTop, Nat.Coprime N M →
      (shapesAtScale A δ N M).ncard=3 := by
  obtain ⟨R,w⟩ := mirror_classification d e j
  refine ⟨√(max R 1),Real.sqrt_pos.mpr (lt_max_of_lt_right one_pos),fun A a => ?_⟩
  have i := (Real.sqrt_nonneg _).trans a
  have k : R≤A^2 := by
    apply (le_max_left R 1).trans
    exact (Real.sqrt_le_iff.mp a).2
  filter_upwards [w (A^2) k margin_pos] with M u c
  obtain ⟨p,q,r,v⟩ := u c
  rw [square_scale i]
  exact (v.toTriple.exact v.covers).2

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.square_scale
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.exactly_three
