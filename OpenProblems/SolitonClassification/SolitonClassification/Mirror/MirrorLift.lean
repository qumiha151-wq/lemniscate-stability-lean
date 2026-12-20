import SolitonClassification.Mirror.FixedCenter

/-! # Image reflections and the local normal criterion for nonzero winding -/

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

def HasMirror (p : Profile) := ∃ z b, MapsImage p p true z b

theorem image_of_label {p q : Profile} {j : Bool} {z b : ℂ} {s r : ℝ}
    (u : z≠0) (v : r≠0) (e : q.X=(sim j z b ∘ p.X) ∘ label s r) :
    MapsImage p q j z b := by
  refine ⟨u,?_⟩
  rw [←range_comp]
  exact (same_range v e).symm

theorem mirror_lift {p : Profile} (i : p.rotation≠0) (z b : ℂ) :
    MapsImage p p true z b ↔
      b=0 ∧ ‖z‖=1 ∧ ∃ s : ℝ, ∀ x, p.X (s-x)=z*conj (p.X (s+x)) := by
  constructor
  · intro h
    have v := h.center
    obtain ⟨k,s,l,_⟩ := self_lift h i
    refine ⟨v,k,s/2,fun x => ?_⟩
    have y := congrFun l (s/2-x)
    simp only [Function.comp_apply,label,sim,mirror,sense,ShapeMoments.Shooting.sign,
      ↓reduceIte,v,add_zero] at y
    rw [show s+ -1*(s/2-x)=s/2+x by ring] at y
    exact y
  rintro ⟨rfl,k,s,v⟩
  apply image_of_label (s:=2*s) (r:= -1) (norm_ne_zero_iff.mp (k.trans_ne one_ne_zero))
    (by norm_num)
  funext t
  have y := v (s-t)
  rw [sub_sub_cancel,show s+(s-t)=2*s+ -1*t by ring] at y
  simpa only [Function.comp_apply,sim,mirror,↓reduceIte,add_zero,label] using y

theorem has_mirror {p : Profile} (i : p.rotation≠0) :
    HasMirror p ↔ p.b=0 ∧ ∃ s, NormalMark p s := by
  constructor
  · rintro ⟨z,b,h⟩
    obtain ⟨_,k,s,v⟩ := (mirror_lift i z b).mp h
    obtain ⟨d,u⟩ := (normal_iff p s).mp ⟨z,k,v⟩
    exact ⟨d,s,u⟩
  rintro ⟨d,s,v⟩
  obtain ⟨z,k,u⟩ := (normal_iff p s).mpr ⟨d,v⟩
  exact ⟨z,0,(mirror_lift i z 0).mpr ⟨rfl,k,s,u⟩⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_lift
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.has_mirror
