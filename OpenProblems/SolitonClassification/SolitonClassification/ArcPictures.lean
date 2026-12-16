import SolitonClassification.ArcSimilarArcs

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images

def point (q : Quad) (t : ℝ) :=
  plane (route (attach q 0) t .x) (route (attach q 0) t .y)

def picture (q : Quad) : Set ℂ := Set.range (point q)

def Candidates (K : Set ℂ) : Set Quad :=
  {q | Effective q ∧ Related (picture q) K}

variable {q : Quad} {c : ClosedUnitFrenetCurve} {m : Marked} {S T : Set ℂ}

theorem point_anchor (a : m.Anchored) :
    point (cut m.signature)=pos m.curve := by
  unfold point
  rw [same_route (p:=attach (cut m.signature) 0) (q:=m.signature)
    (cut_attach (cut m.signature) 0),from_anchor a]
  rfl

theorem picture_anchor (a : m.Anchored) :
    picture (cut m.signature)=Set.range (pos m.curve) := by
  rw [picture,point_anchor a]

theorem contains_traversal (e : Effective q) (h : Traverses q c) :
    q ∈ Candidates (Set.range (pos c)) := by
  refine ⟨e,?_⟩
  have g := regular_self (complete_quad e h)
  obtain ⟨m,a,rfl⟩ := standard_of_quad e
  rw [picture_anchor a.toAnchored]
  apply (related_rates (regular m) g (pos_turns _) (pos_turns _)
    (pos_periodic _) (pos_periodic _) m.curve.period_pos c.period_pos).mpr
  obtain ⟨s,d,hd,j⟩ := h
  rw [same_route (p:=attach (cut m.signature) 0) (q:=m.signature)
    (cut_attach (cut m.signature) 0),from_anchor a.toAnchored] at j
  refine ⟨false,s,d⁻¹,inv_ne_zero hd.ne',fun t => ?_⟩
  have j_t := j t
  change c.k t=m.curve.k (s+t/d)/d at j_t
  rw [j_t]
  simp only [sign,Bool.false_eq_true,↓reduceIte,one_mul,div_eq_inv_mul]

theorem candidate_exists (h : SelfSimilar c) :
    (Candidates (Set.range (pos c))).Nonempty := by
  obtain ⟨q,e,g⟩ := ((four_numbers _).mp h).exists
  exact ⟨q,contains_traversal e g⟩

theorem candidates_same (h : Related S T) :
    Candidates S=Candidates T := by
  ext q
  exact ⟨fun x => ⟨x.1,x.2.trans h⟩,fun x => ⟨x.1,x.2.trans h.symm⟩⟩

theorem related_common (h : q∈Candidates S) (g : q∈Candidates T) : Related S T :=
  h.2.symm.trans g.2

theorem candidate_realization (e : Effective q) :
    ∃ c, SelfSimilar c ∧ picture q=Set.range (pos c) := by
  obtain ⟨m,a,rfl⟩ := standard_of_quad e
  exact ⟨m.curve,marked_flow m,picture_anchor a.toAnchored⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.point_anchor
#print axioms ClosedSimilarity.ShapeMoments.Shooting.contains_traversal
#print axioms ClosedSimilarity.ShapeMoments.Shooting.candidate_exists
#print axioms ClosedSimilarity.ShapeMoments.Shooting.candidates_same
#print axioms ClosedSimilarity.ShapeMoments.Shooting.related_common
#print axioms ClosedSimilarity.ShapeMoments.Shooting.candidate_realization
