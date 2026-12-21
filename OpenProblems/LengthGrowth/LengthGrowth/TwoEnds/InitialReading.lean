import LengthGrowth.TwoEnds.MovingAxis

/-! # Identify the unit interval initial curvature with the signed matched row -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)


theorem Evolution.joined_cont (e : D.Evolution x) (ht : 0 ≤ t) :
    Continuous (D.joined x t) := by
  refine Continuous.if_le (e.continuous_plus.uncurry_left t)
    ((e.continuous_minus.uncurry_left t).comp continuous_id'.neg).neg
    continuous_const continuous_id' ?_
  intro s hs
  change 0 = s at hs
  subst s
  simp only [neg_zero]
  exact (D.meet x ht).1

theorem initial_frame (x : Sources) :
    (D.data x).width 0 = l+m ∧ (D.frame x).offset 0 = m := by
  obtain ⟨u,v⟩ := D.frame_span x 0
  rw [D.span_zero] at u v
  exact ⟨v,u⟩

theorem Evolution.initial_row (e : D.Evolution x) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (D.data x).V 0 z = D.joined x 0 ((l+m)*z-m) := by
  have c : (l+m)*z-m = D.point x 0 z := by
    rw [point,(D.initial_frame x).2]
    exact congrArg (fun u => u*z-m) (D.initial_frame x).1.symm
  rw [c]
  change D.V x 0 z = _
  obtain ⟨s,hs,f⟩ := e.cover D 0 hz
  obtain ⟨p,q⟩ := e.coordinates D 0 s
  obtain ⟨j,k⟩ := e.readV D le_rfl s hs.1
  rcases f with rfl|rfl
  · rw [j,p,D.right.P.panel_place x 0 s (D.right.length 0),D.right.P.place_zero]
    erw [D.joined_pos x 0 (mul_nonneg (zero_le_one.trans (D.right.length 0)) hs.1)]
    rfl
  · rw [k,q,D.left.P.panel_place x 0 s (D.left.length 0),D.left.P.place_zero]
    erw [D.joined_neg x le_rfl (mul_nonneg (zero_le_one.trans (D.left.length 0)) hs.1)]
    rfl

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.initial_row
