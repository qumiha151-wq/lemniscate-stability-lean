import SolitonClassification.Mirror.TwoCenters

/-! # A reflected arclength mark is a center of even curvature -/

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

def MirrorPoint (X : ℝ → ℂ) (s : ℝ) :=
  ∃ z : ℂ, ‖z‖=1 ∧ ∀ t, X (s-t)=z*conj (X (s+t))

theorem induced {p q : Profile} {z b : ℂ} {j : Bool} {s r : ℝ} (n : z≠0)
    (e : q.X=(sim j z b ∘ p.X) ∘ label s r) :
    ∀ t, q.c.k t=r*(ShapeMoments.Shooting.sign j*p.c.k (s+r*t)) := by
  have d : Regular p.X 1 := regular (Images.marked p)
  have v : Regular q.X 1 := regular (Images.marked q)
  have k : Turns p.X p.c.k := pos_turns p.c
  have u : Turns q.X q.c.k := pos_turns q.c
  have y := (k.transformed d j z b).labelled (d.transformed j n b) s r
  rw [←e] at y
  exact fun t => congrFun (v.identified u y) t

theorem MirrorPoint.even {p : Profile} {s : ℝ} (l : MirrorPoint p.X s) : EvenAt p.c.k s := by
  obtain ⟨z,b,k⟩ := l
  have e : p.X=(sim true z 0 ∘ p.X) ∘ label (2*s) (-1) := by
    funext t
    have u := k (s-t)
    rw [sub_sub_cancel,show s+(s-t)=2*s+ -1*t by ring] at u
    simpa only [Function.comp_apply,sim,mirror,↓reduceIte,add_zero,label] using u
  intro x
  have v := induced (norm_ne_zero_iff.mp (b.trans_ne one_ne_zero)) e (s-x)
  rw [show 2*s+ -1*(s-x)=s+x by ring] at v
  simpa [ShapeMoments.Shooting.sign] using v

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.induced
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.MirrorPoint.even
