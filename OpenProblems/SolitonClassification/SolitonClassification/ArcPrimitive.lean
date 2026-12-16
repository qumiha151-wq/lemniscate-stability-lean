import SolitonClassification.ArcCrossing
import SolitonClassification.ArcPeriods
import SolitonClassification.ArcSigns

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {q : Quad} {L : ℝ}

theorem point_regular (d : Effective q) : Regular (point q) 1 := by
  obtain ⟨m,a,rfl⟩ := standard_of_quad d
  rw [point_anchor a.toAnchored]
  exact regular m

theorem primitive_pairs (d : Primitive q L) :
    (pairs (point q) L).Finite := by
  apply finite_pairs (point_regular ⟨L,d.1⟩)
  intro t h g
  rw [primitive_position d t h] at g
  exact d.2 ((unique_cover d t).mpr g)

theorem primitive_record (h : ImageDomain q) :
    ∃! L, Primitive q L ∧ (pairs (point q) L).Finite ∧
    ∀ t, 0<t → (Function.Periodic (point q) t ↔ ∃! n : ℕ, 0<n ∧ t=n*L) := by
  have w := shortest h.1.1
  obtain ⟨t,g⟩ := w.exists
  exact ⟨t,⟨g,primitive_pairs g,primitive_position g⟩,fun _ a => w.unique a.1 g⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.point_regular
#print axioms ClosedSimilarity.ShapeMoments.Shooting.primitive_pairs
#print axioms ClosedSimilarity.ShapeMoments.Shooting.primitive_record
