import LengthGrowth.TwoEnds.SignedRays

/-! # The left tangent fixes the additive constant in the two-arm comparison -/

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

theorem Evolution.rays (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t) :
    D.FrontRay x t A 1 (D.span x t).1 ∧ D.FrontRay x t A (-1) (D.span x t).2 := by
  obtain ⟨u,v⟩ := e.coupled.positive t
  have w := (neg_nonpos.mpr v.le).trans u.le
  exact ⟨e.front_ray D b p ht (.inl rfl) u (by rw [one_mul]; exact right_mem_Icc.mpr w),
    e.front_ray D b p ht (.inr rfl) v (by rw [neg_one_mul]; exact left_mem_Icc.mpr w)⟩

theorem ray_end (x : Sources) (t : ℝ) :
    D.ray x t (-1*(D.span x t).2) 1 = 0 := by
  simp [ray,arcIndex]

theorem ray_start (x : Sources) (t r : ℝ) : D.ray x t r 0 = D.arcIndex x t 0 := by
  rw [ray,mul_zero]

theorem Evolution.centre_estimate (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t) :
    ‖D.centre x t‖ ≤ (D.span x t).2 * (exp (-η*t)/100) * (A+2) +
      9*A*Winding.tail (D.span x t).2 + |(D.data x).elevation t - 1| := by
  have j := (e.rays D b p ht).2.winding (right_mem_Icc.mpr zero_le_one)
  rw [Neumann.Data.rayPlace,D.ray_end,D.ray_start,Neumann.Data.locus_zero,
    Neumann.Data.angle_origin,Winding.circle,sub_self,mul_zero,mul_one,neg_zero,
    show Winding.spin 0 = 1 by simp [Winding.spin]] at j
  let H := (D.data x).elevation t
  have k : ‖D.centre x t - ((H-1:ℝ):ℂ)*Complex.I‖ ≤
      (D.span x t).2 * (exp (-η*t)/100) * (A+2) + 9*A*Winding.tail (D.span x t).2 := by
    refine le_trans (le_of_eq (congrArg _ ?_)) j
    unfold centre H
    push_cast
    ring
  apply (norm_le_norm_sub_add _ _).trans (add_le_add k _)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.centre_estimate
