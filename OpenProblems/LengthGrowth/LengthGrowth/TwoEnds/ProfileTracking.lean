import LengthGrowth.TwoEnds.FrameResidual

/-! # Uniform tracking with a linear rather than quadratic length factor -/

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

def turnOf (a : Profile) (s : ℝ) := ∫ y in (0:ℝ)..s, a.k y
def shape (a : Profile) (s : ℝ) := Winding.spin (turnOf a s) * Winding.body a s

theorem turn_d (a : Profile) (s : ℝ) : HasDerivAt (turnOf a) (a.k s) s :=
  intervalIntegral.integral_hasDerivAt_right ((cont_k a).intervalIntegrable _ _)
    ((cont_k a).stronglyMeasurableAtFilter _ _) (cont_k a).continuousAt

theorem shape_d (h : Matching.Front a) (s : ℝ) :
    HasDerivAt (shape a) (Winding.spin (turnOf a s)) s := by
  have j := (spin_d (turnOf a s)).scomp s (turn_d a s)
  rw [Complex.real_smul] at j
  apply (j.mul ((body_law h).law s)).congr_deriv
  simp only [Function.comp_apply]
  ring

theorem Evolution.angle_bound (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    |D.atAngle x t s - (D.atAngle x t 0 + turnOf a s)| ≤ exp (-η*t)/100 * |s| := by
  have j := (convex_Icc (-(D.span x t).2) (D.span x t).1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => ((e.angle_d D t y).sub (turn_d a y)).hasDerivWithinAt)
    (C := exp (-η*t)/100) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact e.curve_close D b ht hy) (e.origin_mem D t) hs
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,
    Pi.sub_apply,Pi.sub_apply,show turnOf a 0 = 0 by simp [turnOf],sub_zero] at j
  rwa [add_comm,← sub_sub]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.shape_d
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.angle_bound
