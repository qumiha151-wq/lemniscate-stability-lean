import LengthGrowth.TwoEnds.SignedFrame

/-! # Cancellation of the two unit tangents in the frame derivative -/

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

def defectAt (x : Sources) (t s : ℝ) :=
  D.atLength x t s - Winding.spin (D.atAngle x t s)*body a s

theorem Evolution.defect_d (e : D.Evolution x) (t s : ℝ) :
    HasDerivAt (D.defectAt x t)
      (((a.k s - D.atCurve x t s:ℝ):ℂ)*Complex.I*Winding.spin (D.atAngle x t s)*body a s) s := by
  have h := (spin_d (D.atAngle x t s)).scomp s (e.angle_d D t s)
  rw [Complex.real_smul] at h
  apply ((e.length_d D t s).sub (h.mul ((body_law D.right.front).law s))).congr_deriv
  simp only [Function.comp_apply,Complex.ofReal_sub]
  ring

theorem body_bound (h : Matching.Front a) (k : RoundEnd a.k (body a) A) (s : ℝ) :
    ‖body a s‖ ≤ A+1 := by
  rcases le_total 0 s with u|u
  · exact k.bounded s u
  have r : body a (-s) = -body a s := by
    rw [body,body,(h.parity s).2.2.1,(h.parity s).2.2.2]
    push_cast
    ring
  simpa only [r,norm_neg] using k.bounded (-s) (neg_nonneg.mpr u)

theorem Evolution.frame_bound (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    ‖D.defectAt x t s - D.centre x t‖ ≤ exp (-η*t)/100 * (A+1) * |s| := by
  have j := (convex_Icc (-(D.span x t).2) (D.span x t).1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (e.defect_d D t y).hasDerivWithinAt)
    (C := exp (-η*t)/100 * (A+1)) (fun y hy => by
      simp only [norm_mul,Complex.norm_I,spin_norm,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_sub_comm (a.k y)]
      exact mul_le_mul (e.curve_close D b ht hy) (body_bound D.right.front p y)
        (norm_nonneg _) (by positivity)) (e.origin_mem D t) hs
  have z : D.defectAt x t 0 = D.centre x t := by
    rw [defectAt,(body_law D.right.front).start,mul_zero,sub_zero]; rfl
  rwa [z,sub_zero,Real.norm_eq_abs] at j

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.frame_bound
