import LengthGrowth.Inflections.ThreeMoving

/-! # Three persistent simple zeros on intervals with independently moving endpoints -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

variable {M : ℝ}

theorem Clear.two_sides (h : Clear a) (ha : Matching.Front a) (m : 48 ≤ M) (l : 48 ≤ L)
    (u : ∀ s, HasDerivAt f (g s) s)
    (w : ∀ s ∈ Icc (-M) L, |f s - a.k s| ≤ 1/100)
    (j : ∀ s ∈ Icc (-48:ℝ) 48, |g s - a.p s| ≤ 1/100) :
    Three f g (-M) L := by
  obtain ⟨δ,d⟩ := cut_exists
  have v := d.1
  have k := d.2.1
  obtain ⟨p,b,t,ti,pt,z⟩ := h.positive_side d ha.origin.1 l u
    (fun x i => w x ⟨by linarith [i.1],i.2⟩) (fun x i => j x ⟨by linarith [i.1],i.2⟩)
  have u' (s) : HasDerivAt (fun x => -f (-x)) (g (-s)) s := by
    exact ((u (-s)).comp s (hasDerivAt_id' s).neg).neg.congr_deriv (by ring)
  have w' (x) (i : x ∈ Icc 0 M) : |-f (-x) - a.k x| ≤ 1/100 := by
    rw [show -f (-x) - a.k x = -(f (-x) + a.k x) by ring, abs_neg]
    have y := w (-x) ⟨by linarith [i.2],by linarith [i.1]⟩
    rwa [(ha.parity x).1,sub_neg_eq_add] at y
  have j' (x) (i : x ∈ Icc (0:ℝ) 48) : |g (-x) - a.p x| ≤ 1/100 := by
    simpa only [(ha.parity x).2.1] using j (-x) ⟨by linarith [i.2],by linarith [i.1]⟩
  obtain ⟨q,c,r,ri,pr,y⟩ := h.positive_side d ha.origin.1 m u' w' j'
  have a' (x) (i : x ∈ Icc (-δ) δ) (e : f x = 0) : g x < 0 := by
    rcases le_total 0 x with h'|h'
    · exact b x ⟨h',i.2⟩ e
    simpa only [neg_neg] using c (-x) ⟨neg_nonneg.mpr h',by linarith [i.1]⟩ (by simp [e])
  obtain ⟨s,si,ps,a''⟩ := central_crossing u v (neg_neg_iff_pos.mp q) p a'
  obtain ⟨ri₁,ri₂⟩ := ri
  obtain ⟨ti₁,ti₂⟩ := ti
  obtain ⟨si₁,si₂⟩ := si
  refine ⟨-r,s,t,by linarith,by linarith,by linarith,ti₂,pr,ps,pt,?_⟩
  intro x i
  rcases le_total x (-δ) with h'|h'
  · have e := y (-x) ⟨by linarith,by linarith [i.1]⟩
    rw [neg_neg,neg_eq_zero,neg_eq_iff_eq_neg] at e
    simp [e,show x ≠ s by linarith,show x ≠ t by linarith]
  rcases le_total x δ with r'|r'
  · simp [a'' x ⟨h',r'⟩,show x ≠ -r by linarith,show x ≠ t by linarith]
  simp [z x ⟨r',i.2⟩,show x ≠ -r by linarith,show x ≠ s by linarith]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.two_sides
