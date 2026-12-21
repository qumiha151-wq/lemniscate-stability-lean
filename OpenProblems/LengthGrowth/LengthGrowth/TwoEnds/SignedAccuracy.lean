import LengthGrowth.TwoEnds.PanelAccuracy

/-! # The curvature is exponentially close in actual signed arclength with a central derivative bound -/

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


variable {z : ℝ}

theorem Evolution.reach (e : D.Evolution x) (b : Accurate R a.w η C) (t : ℝ) :
    448 ≤ (D.span x t).1 ∧ 448 ≤ (D.span x t).2 := by
  have k := e.coupled.fixed.1
  exact ⟨(show 448 ≤ D.right.len t/2 by linarith [D.right.long_enough b t]).trans
      (D.right.arm_lower k t),
    (show 448 ≤ D.left.len t/2 by linarith [D.left.long_enough b t]).trans
      (D.left.arm_lower k t)⟩

theorem Evolution.accuracy (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 ≤ t)
    (hz : z ∈ Icc (0:ℝ) 1) :
    |D.V x t z - a.k (D.point x t z)| ≤ exp (-η*t)/100 ∧
      (|D.point x t z| ≤ 48 → |D.P x t z - a.p (D.point x t z)| ≤ exp (-η*t)/500) := by
  obtain ⟨s,hs,j⟩ := e.cover D t hz
  obtain ⟨p,q⟩ := e.coordinates D t s
  obtain ⟨v,w⟩ := e.readV D ht s hs.1
  obtain ⟨r,l⟩ := e.readP D ht s hs.1
  rcases j with rfl|rfl
  · rw [p,v,r]
    obtain ⟨u,i⟩ := D.right.panel_accuracy b e.coupled.fixed.1 ht hs
    exact ⟨u,fun h => i ((le_abs_self _).trans h)⟩
  rw [q,w,l,Pi.neg_apply,(D.left.front.parity _).1,(D.left.front.parity _).2.1,
    neg_sub_neg,abs_sub_comm,abs_neg]
  obtain ⟨u,i⟩ := D.left.panel_accuracy b e.coupled.fixed.1 ht hs
  exact ⟨u,fun h => i ((le_abs_self _).trans h)⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.accuracy
