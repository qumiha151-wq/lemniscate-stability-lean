import SolitonClassification.ArcLoose
import SolitonClassification.ArcCovers

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {p : Signature} {q : Quad} {m n : Marked} {c : ClosedUnitFrenetCurve}

/-- No period comparison. These are still directed traversals. -/
def Traverses (q : Quad) (c : ClosedUnitFrenetCurve) :=
  ∃ s d : ℝ, 0<d ∧ ∀ t, c.k t=route (attach q 0) (s+t/d) .k / d

theorem traverses_iff (h : m.Anchored) :
    Traverses (cut m.signature) c ↔
      ∃ (s d : ℝ) (hd : 0<d), Direct (m.change s hd) c := by
  unfold Traverses
  rw [same_route (p:=attach (cut m.signature) 0) (q:=m.signature) (cut_attach (cut m.signature) 0),from_anchor h]
  constructor
  · rintro ⟨s,d,hd,e⟩
    exact ⟨s,d,hd,direct_of_curvature (funext fun t => (e t).symm)⟩
  · rintro ⟨s,d,hd,e⟩
    exact ⟨s,d,hd,fun t => congrFun e.curvature.symm t⟩

theorem forget (d : Canonical p) (h : Describes p c) :
    Effective (cut p) ∧ Traverses (cut p) c := by
  obtain ⟨m,a,rfl⟩ := ((classification p).mp d).exists
  obtain ⟨s,r,w,_,u⟩ := (describes_iff a.toAnchored).mp h
  exact ⟨⟨m.signature 0,by rwa [attach_cut]⟩,
    (traverses_iff a.toAnchored).mpr ⟨s,r,w,u⟩⟩

theorem standard_of_quad (d : Effective q) :
    ∃ m : Marked, m.Standard ∧ cut m.signature=q := by
  obtain ⟨L,h⟩ := d
  obtain ⟨m,a,e⟩ := ((classification _).mp h).exists
  exact ⟨m,a,by rw [e,cut_attach]⟩

theorem connection (a : m.Anchored) (b : n.Anchored)
    (h : Traverses (cut m.signature) c) (k : Traverses (cut n.signature) c) :
    Loose m n := by
  obtain ⟨s,d,hd,e⟩ := h
  obtain ⟨u,r,hr,f⟩ := k
  rw [same_route (p:=attach (cut m.signature) 0) (q:=m.signature) (cut_attach (cut m.signature) 0),from_anchor a] at e
  rw [same_route (p:=attach (cut n.signature) 0) (q:=n.signature) (cut_attach (cut n.signature) 0),from_anchor b] at f
  refine ⟨s-u*r/d,d/r,div_pos hd hr,fun t => ?_⟩
  have w : m.curve.k (s+(t-u)*r/d)/d=n.curve.k (u+(t-u)*r/r)/r :=
    (e ((t-u)*r)).symm.trans (f _)
  rw [mul_div_cancel_right₀ _ hr.ne',add_sub_cancel] at w
  rw [show s-u*r/d+t/(d/r)=s+(t-u)*r/d by rw [div_div_eq_mul_div];ring]
  rw [div_div_eq_mul_div,mul_div_right_comm]
  exact (eq_div_iff hr.ne').mp w |>.symm

theorem complete_quad (d : Effective q) (h : Traverses q c) : SelfSimilar c := by
  obtain ⟨m,e,rfl⟩ := standard_of_quad d
  obtain ⟨s,_,hd,w⟩ := (traverses_iff e.toAnchored).mp h
  exact solves_self (carry (m:=m.shift s hd) w.curvature)

theorem four_numbers (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! q : Quad, Effective q ∧ Traverses q c := by
  constructor
  · intro h
    obtain ⟨p,d,k⟩ := ((all_shapes c).mp h).exists
    have g := forget d k
    refine ⟨cut p,g,?_⟩
    rintro q ⟨w,r⟩
    obtain ⟨m,a,t⟩ := standard_of_quad g.1
    obtain ⟨n,b,e⟩ := standard_of_quad w
    rw [←e] at r ⊢
    have u := g.2
    rw [←t] at u ⊢
    exact loose_invariants b a (connection b.toAnchored a.toAnchored r u)
  · intro h
    obtain ⟨_,e,g⟩ := h.exists
    exact complete_quad e g

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.traverses_iff
#print axioms ClosedSimilarity.ShapeMoments.Shooting.connection
#print axioms ClosedSimilarity.ShapeMoments.Shooting.complete_quad
#print axioms ClosedSimilarity.ShapeMoments.Shooting.four_numbers
