import SolitonClassification.ArcCopies
import SolitonClassification.ArcPrimitive

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {c : ClosedUnitFrenetCurve} {S T : Set ℂ} {q : Quad}

/-- Four real entries. Only the auxiliary length is quantified.
For a given positive length the signed comparisons are finite. -/
theorem image_domain_test (q : Quad) :
    ImageDomain q ↔ ∃ L, Canonical (attach q L) ∧ minimum (attach q L) q := by
  constructor
  · intro h
    obtain ⟨L,g⟩ := h.1.1
    refine ⟨L,g,(minimum_iff g).mpr ?_⟩
    rw [cut_attach]
    exact h
  · rintro ⟨L,g,d⟩
    have e := (minimum_iff g).mp d
    rw [cut_attach] at e
    exact e

theorem code_iff (q : Quad) (S : Set ℂ) :
    ImageCode q S ↔ ImageDomain q ∧ Related (picture q) S :=
  ⟨fun h => ⟨image_domain h,h.1.2⟩,fun h => (code_invariant h.2).mp h.1⟩

theorem realizes_code (d : ImageCode q S) : realized S := by
  obtain ⟨c,h,k,_⟩ := images_realized (image_domain d)
  exact related_realized ⟨c,h,k⟩ d.1.2

/-- An arbitrary subset of the plane is the exact image of a closed
self-similar immersion if and only if it has a unique four-number code. -/
theorem all_images (S : Set ℂ) :
    realized S ↔ ∃! q, ImageDomain q ∧ Related (picture q) S := by
  simp_rw [←code_iff]
  constructor
  · rintro ⟨c,h,rfl⟩
    exact unlabelled h
  · intro h
    obtain ⟨_,d⟩ := h.exists
    exact realizes_code d

def LiesIn (c : ClosedUnitFrenetCurve) (q : Quad) :=
  ∃ S, Related (picture q) S ∧ Set.range (pos c) ⊆ S

/-- No analyticity is assumed on c. Even inclusion in a similar copy
of an admissible picture suffices. This includes curves with crossings. -/
theorem inside_picture (h : ImageDomain q) (k : LiesIn c q) :
    SelfSimilar c ∧ ImageCode q (Set.range (pos c)) := by
  obtain ⟨S,d,g⟩ := k
  have b := (code_iff q S).mpr ⟨h,d⟩
  obtain ⟨a,e⟩ := subset_realized (realizes_code b) g
  exact ⟨a,e.symm ▸ b⟩

theorem from_image_alone (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! q, ImageDomain q ∧ LiesIn c q := by
  constructor
  · intro g
    obtain ⟨q,h⟩ := (unlabelled g).exists
    exact ⟨q,⟨image_domain h,_,h.1.2,Subset.rfl⟩,
      fun _ a => (unlabelled g).unique (inside_picture a.1 a.2).2 h⟩
  · intro d
    obtain ⟨_,a,b⟩ := d.exists
    exact (inside_picture a b).1

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.image_domain_test
#print axioms ClosedSimilarity.ShapeMoments.Shooting.code_iff
#print axioms ClosedSimilarity.ShapeMoments.Shooting.realizes_code
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_images
#print axioms ClosedSimilarity.ShapeMoments.Shooting.inside_picture
#print axioms ClosedSimilarity.ShapeMoments.Shooting.from_image_alone
