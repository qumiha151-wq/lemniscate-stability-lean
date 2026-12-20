import SolitonClassification.Mirror.OrientedMark

/-! # A label determines an image even if a negative mark requires a reflection -/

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

open ShapeMoments.Shooting

def Label (σ a : ℝ) (N M : ℕ) (p : Profile) :=
  ∃ q x, Equivalent p q ∧ Origin q x ∧ ExactLabel σ a N M q x

theorem Label.same {σ a : ℝ} {N M : ℕ} {p q : Profile}
    (u : Label σ a N M p) (v : Label σ a N M q) (h : Sign σ) (i : Axis a) (j : 0<N) :
    Equivalent p q := by
  obtain ⟨_,_,b,o,y⟩ := u
  obtain ⟨_,_,c,w,z⟩ := v
  exact Related.trans b (Related.trans (y.identify h i j o w z) (Related.symm c))

theorem Resolves.label {B δ : ℝ} {N M : ℕ} {p : Profile} {s : ℝ}
    (b : Resolves B δ N) (v : LongForm B δ N M p) (m : MirrorPoint p.X s) {κ σ a : ℝ}
    (i : Sign κ) (c : 0<κ*p.c.k s) (h : Sign σ) (r : p.rotation=σ*N*(2*π))
    (j : Axis a) (k : |relativeStress p s-level a|<margin) :
    Label (κ*σ) a N M p := by
  obtain ⟨q,x,e,t,u,w⟩ := v.representative m i c r
  exact ⟨q,x,e,t.origin,(b t (sign_product i h) w).exact_of_near j (by rwa [u])⟩

theorem Counted.nonzero {N M : ℕ} {p : Profile} (c : Counted N M p) (j : 0<N) :
    p.rotation≠0 := by
  have w : 0 < |p.rotation| := by rw [c.winding];positivity
  exact abs_pos.mp w

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Label.same
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Resolves.label
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Counted.nonzero
