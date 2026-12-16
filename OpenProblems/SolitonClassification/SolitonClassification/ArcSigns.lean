import SolitonClassification.ArcImages
import SolitonClassification.ArcOpposites
import SolitonClassification.ArcScore

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {p : Signature} {q : Quad} {m : Marked} {i : Direction}

/-- Maximize on a common finite set of parameter values, once per direction. -/
def options (p : Signature) : Set Quad :=
  {q | ∃ i, Winner p (score i p) q}

theorem winner_iff_direction (a : m.Standard) :
    Winner m.signature (score i m.signature) q ↔ HasDirection m.curve q i := by
  obtain ⟨s,h⟩ := (signed i m).top_exists
  have w := top_winner i a.toAnchored h
  have d := new_direction a h
  exact ⟨fun e => (winner_unique w e) ▸ d,fun e => (direction_unique d e) ▸ w⟩

theorem one_winner (h : Canonical p) (i : Direction) :
    ∃! q, Winner p (score i p) q := by
  obtain ⟨m,a,rfl⟩ := ((classification _).mp h).exists
  simp_rw [winner_iff_direction a]
  exact direction_basis a i

theorem options_exact (h : Canonical p) :
    options p=Candidates (picture (cut p)) := by
  obtain ⟨m,a,rfl⟩ := ((classification _).mp h).exists
  rw [picture_anchor a.toAnchored]
  ext q
  constructor
  · rintro ⟨i,e⟩
    exact direction_candidate (marked_flow m) ((winner_iff_direction a).mp e)
  · intro e
    obtain ⟨i,w⟩ := has_direction (marked_flow m) e
    exact ⟨i,(winner_iff_direction a).mpr w⟩

def minimum (p : Signature) (q : Quad) :=
  q∈options p ∧ ∀ x∈options p, toLex q≤toLex x

theorem minimum_iff (h : Canonical p) :
    minimum p q ↔ ImageCode q (picture (cut p)) := by
  rw [minimum,options_exact h,ImageCode]

theorem finite_image_rule (h : Canonical p) :
    (pool p).Finite ∧ (options p).encard≤↑(4:ℕ) ∧
    (∀ i, ∃! q, Winner p (score i p) q) ∧
    ∃! q, minimum p q := by
  refine ⟨pool_finite h,by rw [options_exact h];exact at_most_four _,one_winner h,?_⟩
  simp_rw [minimum_iff h]
  exact least_code ⟨cut p,⟨⟨p 0,by rwa [attach_cut]⟩,Related.refl _⟩⟩

theorem finite_comparison {p' : Signature} {q' : Quad}
    (h : Canonical p) (g : Canonical p') (e : minimum p q) (f : minimum p' q') :
    Related (picture (cut p)) (picture (cut p')) ↔ q=q' :=
  same_code ((minimum_iff h).mp e) ((minimum_iff g).mp f)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.one_winner
#print axioms ClosedSimilarity.ShapeMoments.Shooting.options_exact
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_image_rule
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_comparison
