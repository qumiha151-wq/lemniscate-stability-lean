import LengthGrowth.ActualFlow.ShortPanel
import LengthGrowth.ActualFlow.ShortPieces
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

open Budget

/-- The nominal and two response polynomials are joined by integer
equalities at consecutive nodes. No derivatives are matched. -/
structure Chain (p : ℕ → Panel) : Prop where
  valid : ∀ i, i < 64 → (p i).Valid i
  meet : ∀ i, i < 63 → (p i).Meets (p (i+1))
  initY : evalAt (p 0).y 0 = startY
  initW : ∀ j, evalAt ((p 0).w j) 0 = startW j
  endY : evalAt (p 63).y 1 = stopY
  endW : ∀ j, evalAt ((p 63).w j) 1 = stopW j

def Shape (a : Profile) (v : V2) (r : ℝ) : Prop :=
  ‖v‖ ≤ shot ∧ profileState a 0 = initialState v ∧
  (∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)) ∧
  (∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube * Real.exp (-t/5)) ∧
  5/2 < r ∧ r < 21/8 ∧
  ∀ s, (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0)

def Front : Prop := ∃ a v r, Shape a v r

namespace Chain
variable {p : ℕ → Panel} (h : Chain p)
include h

theorem continuous_trial :
    ∃ c : Certificate, (∀ v, c.init v = initialState v) ∧
      ∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), c.Y s = (p i).Y i s := by
  let ys := fun i => (p i).Y i
  let ws := fun i => (p i).W i
  obtain ⟨Y,cy,ey,ly,ry⟩ := pieces ys (fun i _ => continuous_iff_continuousAt.mpr
    (fun s => (sample_deriv i (p i).y s).continuousAt))
    (fun i hi => ((p i).end_meets hi (h.meet i hi)).1)
  obtain ⟨W,cw,ew,lw,rw'⟩ := pieces ws (fun i _ => continuous_iff_continuousAt.mpr
    (fun s => (response_deriv i (p i).w s).continuousAt))
    (fun i hi => ((p i).end_meets hi (h.meet i hi)).2)
  have start (v : V2) : Y 0 + W 0 v = initialState v := by
    have hz : (0:ℝ) ∈ Icc (t 0) (t (0+1)) := by norm_num [t,tick]
    rw [ey 0 (by decide) 0 hz,ew 0 (by decide) 0 hz]
    change sample _ (localTime 0 0) + response _ (localTime 0 0) v = _
    rw [show localTime 0 0 = 0 by simpa only [t_zero] using local_zero 0]
    exact sample_first h.initY h.initW v
  have stop : Y 48 = Y48 ∧ W 48 = W48 := by
    have hz : (48:ℝ) ∈ Icc (t 63) (t (63+1)) := by norm_num [t,tick]
    rw [ey 63 (by decide) 48 hz,ew 63 (by decide) 48 hz]
    change sample _ (localTime 63 48) = _ ∧ response _ (localTime 63 48) = _
    have u := local_one 63 (by decide)
    rw [show 63+1 = (64:ℕ) by rfl,t_last] at u
    rw [u]
    exact sample_last h.endY h.endW
  have freq (v : V2) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 48) :
      Y s 4 + W s v 4 = initialState v 4 := by
    obtain ⟨i,hi,ht⟩ := mesh_cover hs
    rw [ey i hi s ht,ew i hi s ht]
    exact (h.valid i hi).freq v s
  refine ⟨{ Y := Y, W := W, base := cy, frame := cw, fixed := ?_, local_test := ?_,
            rows := ?_, start := ?_, stopY := stop.1, stopW := stop.2 }, start, ey⟩
  · intro v s
    rcases le_total s 0 with hs | hs
    · rw [ly s hs,lw s hs]
    rw [freq v 0 (by constructor <;> norm_num)]
    rcases le_total s 48 with hu | hu
    · exact freq v s ⟨hs,hu⟩
    rw [ry s hu,rw' s hu]
    exact freq v 48 (by constructor <;> norm_num)
  · intro i hi s hs
    have h' := Ioo_subset_Icc_self hs
    have h₁ := (h.valid i hi).rows hi h'
    have h₂ := (h.valid i hi).local_data hi h'
    rw [ey i hi s h',ew i hi s h']
    exact ⟨h₁.2.1,h₂.1,_,_,pieces_deriv ey hi hs (sample_deriv i (p i).y s),
      pieces_deriv ew hi hs (response_deriv i (p i).w s),h₂.2⟩
  · intro i hi s hs
    have h' := Ioo_subset_Icc_self hs
    rw [ey i hi s h']
    exact ((h.valid i hi).rows hi h').2.2
  · intro v
    rw [start]
    exact initial_flip v

theorem to_front (middle : 1/20 < Signed.scale ((p 10).y 0) (1/2)) : Front := by
  obtain ⟨c,initial,vals⟩ := h.continuous_trial
  have signs (i : ℕ) (hi : i < 64) (s : ℝ) (hs : s ∈ Icc (t i) (t (i+1))) :
      SignTest i (c.Y s) := by
    rw [vals i hi s hs]
    exact ((h.valid i hi).rows hi hs).1
  have mid : 1/20 < c.Y (21/8) 0 := by
    rw [vals 10 (by decide) _ (by norm_num [t,tick]),Panel.Y,
      show localTime 10 (21/8) = 1/2 by norm_num [localTime,t,tick,speed]]
    exact middle
  obtain ⟨a,v,r,hv,ha,_,odd,tail,hr⟩ := c.signed_profile signs mid
  exact ⟨a,v,r,hv,ha.trans (initial v),odd,tail,hr⟩

end Chain

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Chain.to_front
