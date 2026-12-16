import SolitonClassification.ArcCriterion
import SolitonClassification.MomentEquivalence
import SolitonClassification.MomentSameBend

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {p : Signature} {m n : Marked} {c : ClosedUnitFrenetCurve}

/-- Compare signed curvature after positive scaling and a phase change.
The next lemma gives the corresponding rigid motion in coordinates. -/
def Describes (p : Signature) (c : ClosedUnitFrenetCurve) : Prop :=
  ∃ s d : ℝ, 0<d ∧ c.period=d*p 0 ∧
    ∀ t, c.k t=route p (s+t/d) .k / d

theorem describes_iff (a : m.Anchored) :
    Describes m.signature c ↔ ∃ (s d : ℝ) (hd : 0<d), c.period=d*m.curve.period ∧
      Direct (m.change s hd) c := by
  unfold Describes
  rw [from_anchor a]
  constructor
  · rintro ⟨s,d,hd,k,e⟩
    exact ⟨s,d,hd,k,direct_of_curvature (funext fun t => (e t).symm)⟩
  · rintro ⟨s,d,hd,k,e⟩
    exact ⟨s,d,hd,k,fun t => congrFun e.curvature.symm t⟩

theorem normalized_iff (a : m.Anchored) :
    Describes m.signature n.curve ↔ Similar m n :=
  (describes_iff a).trans (similar_iff_direct m n).symm

theorem produces (h : Canonical p) :
    ∃ c : ClosedUnitFrenetCurve, c.period=p 0 ∧
      (∀ t, c.x t=route p t .x ∧ c.y t=route p t .y ∧
        c.tx t=route p t .tx ∧ c.ty t=route p t .ty ∧
        c.k t=route p t .k ∧ c.v t=route p t .v) ∧
      SelfSimilar c ∧ Describes p c := by
  obtain ⟨m,d,rfl⟩ := ((classification p).mp h).exists
  refine ⟨m.curve,rfl,?_,marked_flow m,(normalized_iff d.toAnchored).mpr (Similar.refl m)⟩
  rw [from_anchor d.toAnchored]
  exact fun t => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gives_flow (h : Canonical p) (r : Describes p c) : SelfSimilar c := by
  obtain ⟨m,d,rfl⟩ := ((classification p).mp h).exists
  obtain ⟨s,_,hd,_,w⟩ := (describes_iff d.toAnchored).mp r
  exact solves_self (carry (m:=m.shift s hd) w.curvature)

/-- Global analytic return equation with a finite comparison rule.
The proof of the correspondence uses only normalization and uniqueness. -/
theorem all_shapes (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! p : Signature, Canonical p ∧ Describes p c := by
  constructor
  · intro g
    obtain ⟨a,b,u,w,e⟩ := (three_criteria c).2.2.mpr g
    let n : Marked := ⟨c,a,b,u,w,e⟩
    obtain ⟨m,d,k⟩ := n.representative
    refine ⟨m.signature,⟨(canonical_iff d.toAnchored).mpr d,
      (normalized_iff d.toAnchored).mpr k.symm⟩,?_⟩
    rintro p ⟨h,f⟩
    obtain ⟨l,z,rfl⟩ := ((classification p).mp h).exists
    have t : Similar l n := (normalized_iff z.toAnchored).mp f
    exact congrArg Marked.signature (z.unique d (t.trans k))
  · intro g
    obtain ⟨p,d,w⟩ := g.exists
    exact gives_flow d w

theorem all_recurring (c : ClosedUnitFrenetCurve) :
    Recurs c ↔ ∃! p : Signature, Canonical p ∧ Describes p c :=
  (three_criteria c).1.symm.trans (all_shapes c)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.describes_iff
#print axioms ClosedSimilarity.ShapeMoments.Shooting.produces
#print axioms ClosedSimilarity.ShapeMoments.Shooting.gives_flow
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_shapes
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_recurring
