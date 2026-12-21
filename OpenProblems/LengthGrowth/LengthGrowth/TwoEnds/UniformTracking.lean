import LengthGrowth.TwoEnds.LinearTracking

/-! # Translation-free uniform convergence on the growing signed interval -/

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

def toleranceAt (x : Sources) (A t : ℝ) :=
  2 * (A+1) * (D.data x).width t * (exp (-η*t)/100) + ‖D.centre x t‖

theorem Evolution.tolerance_limit (e : D.Evolution x) (b : Accurate R a.w η C) (A : ℝ) :
    Tendsto (D.toleranceAt x A) atTop (𝓝 0) := by
  have h := (((D.width_decay x 1).div_const 100).const_mul (2*(A+1))).add
    (e.centre_limit D b).norm
  unfold toleranceAt
  simpa only [pow_one,zero_div,mul_zero,norm_zero,add_zero,mul_div_assoc,mul_assoc]
    using h

theorem Evolution.position_error (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    ‖D.atLength x t s - D.rotated x t s‖ ≤ D.toleranceAt x A t := by
  apply (norm_le_norm_sub_add _ (D.centre x t)).trans
  rw [sub_right_comm,toleranceAt]
  have j := p.nonneg
  exact add_le_add_left ((e.tracking D b p ht hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e.distance_le D hs)
      (by positivity)) (by positivity))) _

theorem Evolution.uniform_profile (e : D.Evolution x) (b : Accurate R a.w η C)
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ t in atTop, ∀ s ∈ Icc (-(D.span x t).2) (D.span x t).1,
      ‖D.atLength x t s - D.rotated x t s‖ < ε := by
  obtain ⟨A,p⟩ := round_end D.right.front
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (e.tolerance_limit D b A).eventually (gt_mem_nhds h)] with t ht j
  exact fun _ hs => (e.position_error D b p ht hs).trans_lt j

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.uniform_profile
