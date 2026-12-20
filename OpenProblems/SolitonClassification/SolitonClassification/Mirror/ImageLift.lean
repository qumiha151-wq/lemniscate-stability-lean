import SolitonClassification.Mirror.NormalCriterion

/-! # Lifting arbitrary similarities of images to the physical arclength line -/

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

abbrev sense := ShapeMoments.Shooting.sign

def MapsImage (p q : Profile) (j : Bool) (z b : ℂ) :=
  z≠0 ∧ range q.X=sim j z b '' range p.X

theorem sense_sign (j : Bool) : Sign (sense j) := by
  cases j
  · exact .inl rfl
  exact .inr rfl

theorem lifted {p q : Profile} {j : Bool} {z b : ℂ} (h : MapsImage p q j z b) :
    ∃ s r, |r|=1/‖z‖ ∧ q.X=(sim j z b ∘ p.X) ∘ label s r ∧ Change p q (sense j) s r := by
  have v : Regular p.X 1 := regular (Images.marked p)
  have w : Regular q.X 1 := regular (Images.marked q)
  have d := v.transformed j h.1 b
  have k : (range (sim j z b ∘ p.X) ∩ range q.X).Infinite := by
    rw [range_comp,←h.2,inter_self]
    exact infinite_image w
  obtain ⟨s,r,f,e⟩ := infinite_overlap d w ((Images.periodic p).comp _)
    (Images.periodic q) p.c.period_pos q.c.period_pos k
  rw [mul_one] at f
  have u : 0 < |r| := f.symm ▸ one_div_pos.mpr (norm_pos_iff.mpr h.1)
  exact ⟨s,r,f,e,sense_sign _,abs_pos.mp u,induced h.1 e⟩

theorem self_lift {p : Profile} {j : Bool} {z b : ℂ} (h : MapsImage p p j z b)
    (v : p.rotation≠0) :
    ‖z‖=1 ∧ ∃ s, p.X=(sim j z b ∘ p.X) ∘ label s (sense j) ∧
      Change p p (sense j) s (sense j) := by
  obtain ⟨s,r,i,e,d⟩ := lifted h
  have k := d.same_scale rfl
  rw [k,one_div,eq_comm,inv_eq_one] at i
  rw [d.orientation v] at e d
  exact ⟨i,s,e,d⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.lifted
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.self_lift
