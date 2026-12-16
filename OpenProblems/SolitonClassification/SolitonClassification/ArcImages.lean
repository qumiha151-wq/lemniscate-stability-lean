import SolitonClassification.ArcDirections
import Mathlib.Order.PiLex
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {c d : ClosedUnitFrenetCurve} {q p : Quad} {S T : Set ℂ}

/-- The shape of the image ignores orientation, mirror symmetry and covers. -/
def ImageCode (q : Quad) (S : Set ℂ) : Prop :=
  q∈Candidates S ∧ ∀ p∈Candidates S, toLex q≤toLex p

theorem least_code (h : (Candidates S).Nonempty) : ∃! q, ImageCode q S := by
  have f := finite_of_encard_le_coe (at_most_four S)
  obtain ⟨q,g,k⟩ := Set.exists_min_image _ toLex f h
  exact ⟨q,⟨g,k⟩,fun p a => toLex.injective (le_antisymm (a.2 _ g) (k _ a.1))⟩

theorem unlabelled (h : SelfSimilar c) :
    ∃! q, ImageCode q (Set.range (pos c)) := least_code (candidate_exists h)

theorem code_invariant (k : Related S T) :
    ImageCode q S ↔ ImageCode q T := by
  rw [ImageCode,ImageCode,candidates_same k]

theorem same_code (f : ImageCode q S) (g : ImageCode p T) :
    Related S T ↔ q=p := by
  constructor
  · intro h
    exact (least_code (S:=T) ⟨p,g.1⟩).unique ((code_invariant h).mp f) g
  · rintro rfl
    exact related_common f.1 g.1

def ImageDomain (q : Quad) := ImageCode q (picture q)

theorem image_domain (f : ImageCode q S) : ImageDomain q :=
  (code_invariant f.1.2).mpr f

theorem images_realized (h : ImageDomain q) :
    ∃ c, SelfSimilar c ∧ Set.range (pos c)=picture q ∧
      ImageCode q (Set.range (pos c)) := by
  obtain ⟨c,g,e⟩ := candidate_realization h.1.1
  exact ⟨c,g,e.symm,e ▸ (show ImageCode q (picture q) from h)⟩

theorem images_classified (h : SelfSimilar c) (g : SelfSimilar d) :
    Related (Set.range (pos c)) (Set.range (pos d)) ↔
    ∃! q, ImageDomain q ∧ ImageCode q (Set.range (pos c)) ∧
      ImageCode q (Set.range (pos d)) := by
  constructor
  · intro t
    obtain ⟨q,e⟩ := (unlabelled h).exists
    exact ⟨q,⟨image_domain e,e,(code_invariant t).mp e⟩,
      fun _ a => (unlabelled g).unique a.2.2 ((code_invariant t).mp e)⟩
  · intro t
    obtain ⟨_,_,a,b⟩ := t.exists
    exact related_common a.1 b.1

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.least_code
#print axioms ClosedSimilarity.ShapeMoments.Shooting.unlabelled
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_code
#print axioms ClosedSimilarity.ShapeMoments.Shooting.images_realized
#print axioms ClosedSimilarity.ShapeMoments.Shooting.images_classified
