import LengthGrowth.TwoEnds.ProfileTracking

/-! # The signed profile with the actual central tangent tracks the whole growing curve -/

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

open LengthGrowth.Winding
variable {r δ : ℝ}

def rotated (x : Sources) (t s : ℝ) := Winding.spin (D.atAngle x t 0)*shape a s

theorem Evolution.tracking (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    ‖D.atLength x t s - D.centre x t - D.rotated x t s‖ ≤
      2 * (A+1) * |s| * (exp (-η*t)/100) := by
  let F := Winding.spin (D.atAngle x t s)*body a s
  have k : ‖D.atLength x t s - D.centre x t - F‖ ≤ exp (-η*t)/100 * (A+1) * |s| := by
    rw [sub_right_comm]
    exact e.frame_bound D b p ht hs
  have v : ‖F - D.rotated x t s‖ ≤ exp (-η*t)/100 * |s| * (A+1) := by
    rw [rotated,shape,← mul_assoc,← spin_add,show F = Winding.spin (D.atAngle x t s)*body a s
      from rfl,← sub_mul,norm_mul]
    exact mul_le_mul ((spin_lip _ _).trans (e.angle_bound D b ht hs))
      (body_bound D.right.front p s) (norm_nonneg _) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ F _).trans
    ((add_le_add k v).trans_eq (by ring))

theorem Evolution.distance_le (e : D.Evolution x)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    |s| ≤ (D.data x).width t := by
  obtain ⟨p,q⟩ := e.coupled.positive t
  rw [D.width_eq,abs_le]
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem rotated_norm (x : Sources) (t s : ℝ) :
    ‖D.rotated x t s‖ = ‖body a s‖ := by
  simp only [rotated,shape,norm_mul,spin_norm,one_mul]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.tracking
