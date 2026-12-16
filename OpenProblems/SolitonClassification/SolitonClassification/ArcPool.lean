import SolitonClassification.ArcDirections

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {p : Signature} {x y : Quad} {i : Direction} {m : Marked}

/-- The only time needed on a circle is zero. -/
def pool (p : Signature) := {t | t∈stationary p ∧ (equilibrium p → t=0)}

theorem pool_finite (h : Canonical p) : (pool p).Finite := by
  by_cases e : equilibrium p
  · exact (Set.finite_singleton (0:ℝ)).subset (fun _ g => g.2 e)
  · exact (finite_candidates h.1 h.2.1 e).1.subset (fun _ g => g.1)

def Above (x y : Quad) :=
  y 0=x 0 ∧ y 1≤x 1 ∧ (y 1=x 1 → y 2≤x 2 ∧ (y 2=x 2 → y 3≤x 3))

theorem Above.antisymm (h : Above x y) (g : Above y x) : x=y := by
  have k := le_antisymm g.2.1 h.2.1
  have u := le_antisymm (g.2.2 k).1 (h.2.2 k.symm).1
  have w := le_antisymm ((g.2.2 k).2 u) ((h.2.2 k.symm).2 u.symm)
  funext j
  fin_cases j
  · exact g.1
  · exact k
  · exact u
  · exact w

def Winner (p : Signature) (f : ℝ → Quad) (q : Quad) :=
  (∃ t∈pool p, f t=q) ∧ ∀ t∈pool p, Above q (f t)

theorem winner_unique {f : ℝ → Quad} (a : Winner p f x) (b : Winner p f y) : x=y := by
  obtain ⟨t,g,rfl⟩ := a.1
  obtain ⟨s,e,rfl⟩ := b.1
  exact (a.2 _ e).antisymm (b.2 _ g)

theorem zero_in_pool (a : m.Anchored) : 0∈pool m.signature := by
  unfold pool stationary
  rw [from_anchor a]
  exact ⟨⟨⟨le_rfl,m.curve.period_pos.le⟩,a.stationary⟩,fun _ => rfl⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.pool_finite
#print axioms ClosedSimilarity.ShapeMoments.Shooting.winner_unique
#print axioms ClosedSimilarity.ShapeMoments.Shooting.zero_in_pool
