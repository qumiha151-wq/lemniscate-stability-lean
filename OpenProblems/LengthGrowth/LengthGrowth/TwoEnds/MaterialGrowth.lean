import LengthGrowth.TwoEnds.MaterialRestart
import LengthGrowth.ActualFlow.SmoothOutcome

/-! # Smooth forward normal free elastic flows of every turning number grow at the same logarithmic rate -/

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


open Asymptotics

theorem Evolution.material_limit (e : D.Evolution x) {Z : ℝ → ℝ → ℝ}
    (h : (D.data x).Transported n Z) :
    Tendsto (fun t : ℝ => planeLength (afterOne ((D.data x).mx Z) t)
      (afterOne ((D.data x).my Z) t) / (t^((1:ℝ)/4) * Real.log t))
        atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * a.w)) := by
  apply after_one_limit
  refine (e.driven_limit D).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [h.same_length _ ht]

end System

open Asymptotics

theorem smooth_all_turns :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, ∃ X Y θ K P S V : ℝ → ℝ → ℝ,
      Neumann.SmoothFlow j X Y θ K P S V ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop ∧
      ¬ ((fun t => planeLength (X t) (Y t)) =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) := by
  obtain ⟨a,h,_⟩ := clear_profile
  obtain ⟨η,C,B,_,_,_,_,q⟩ := aligned_solution h
  have hw : 0 < a.w := by linarith [h.freq.1]
  have hp : 0 < 2 * (2:ℝ)^((1:ℝ)/4) * a.w := by positivity
  refine ⟨_,hp,?_⟩
  intro j
  obtain ⟨R,k,v⟩ := (q.and (eventually_ge_atTop |(j:ℝ)*π|)).exists
  obtain ⟨D,x,e,i⟩ := k j v
  obtain ⟨Z,g⟩ := i.transport_exists _
  have b := e.material_limit D g
  have d := growth_diverges (L := fun t => planeLength (afterOne ((D.data x).mx Z) t)
    (afterOne ((D.data x).my Z) t)) hp b
  exact ⟨_,_,_,_,_,_,_,g.smooth_flow _,b,d,growth_not_bigO d⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.material_limit
#print axioms LengthGrowth.TwoEnds.Motion.smooth_all_turns
