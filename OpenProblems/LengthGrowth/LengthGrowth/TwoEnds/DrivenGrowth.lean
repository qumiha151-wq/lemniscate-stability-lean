import LengthGrowth.TwoEnds.DrivenLoop
import LengthGrowth.ActualFlow.LoopOutcome

/-! # One logarithmic length coefficient for the physical closed curves in every signed turning class -/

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


theorem stride_limit (x : Sources) :
    ∃ b : ℝ, Tendsto (fun t => (D.data x).stride t - a.w*t) atTop (𝓝 b) := by
  have h := D.span_limit x
  have p := ((h.fst_nhds.add h.snd_nhds).add_const (l+m)).div_const 2
  refine ⟨_,p.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change ((D.span x t).1 - lengthAt l a.w t +
    ((D.span x t).2 - lengthAt m a.w t) + (l+m))/2 = (D.frame x).width t/2 - a.w*t
  rw [(D.frame_span x t).2,lengthAt,lengthAt,max_eq_left ht]
  ring

theorem Evolution.driven_limit (e : D.Evolution x) :
    Tendsto (fun t : ℝ => planeLength ((D.data x).pathX t) ((D.data x).pathY t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * a.w)) := by
  obtain ⟨_,p⟩ := D.stride_limit x
  refine (read_clock (exp 2) p).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [((e.aligned D).physical _).length ht,Neumann.Data.pace,loopScale_eq ht,loopClock,mul_assoc]

end System

theorem driven_all_turns :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, ∃ (X Y θ K A : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
      Neumann.DrivenLoop j X Y θ K A v ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) := by
  obtain ⟨a,h,_⟩ := clear_profile
  obtain ⟨η,C,B,_,_,_,_,q⟩ := aligned_solution h
  have hp : 0 < a.w := by linarith [h.freq.1]
  refine ⟨2 * (2:ℝ)^((1:ℝ)/4) * a.w,by positivity,?_⟩
  intro j
  obtain ⟨R,k,v⟩ := (q.and (eventually_ge_atTop |(j:ℝ)*π|)).exists
  obtain ⟨D,x,e,i⟩ := k j v
  exact ⟨_,_,_,_,_,_,i.physical _,e.driven_limit D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.driven_limit
#print axioms LengthGrowth.TwoEnds.Motion.driven_all_turns
