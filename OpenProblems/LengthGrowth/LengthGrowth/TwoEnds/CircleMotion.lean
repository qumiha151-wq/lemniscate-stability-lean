import LengthGrowth.TwoEnds.ArcDisk

/-! # The circle mean under rotations and a small translation -/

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

open LengthGrowth.Winding
variable {f : ℂ → ℝ} {u : ℂ}

theorem unit_mean (k : ‖u‖ = 1) (f : ℂ → ℝ) :
    uniform (fun z => f (u*z)) = uniform f := by
  have j : Winding.spin u.arg = u := by
    simpa only [k,Complex.ofReal_one,one_mul,Winding.spin] using Complex.norm_mul_exp_arg_mul_I u
  have e (s : ℝ) : u*Winding.circle s = Winding.circle (u.arg+s) := by
    rw [Winding.circle,Winding.circle,spin_add,j,mul_assoc]
  have p : Function.Periodic (fun s => f (Winding.circle s)) (2*π) := circle_period.comp f
  unfold uniform
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_left (fun s => f (Winding.circle s)) u.arg,add_zero,
    p.intervalIntegral_add_eq _ 0,zero_add]

theorem unit_test (k : ‖u‖ = 1) (j : Winding.Test f) (b : ℂ) :
    Winding.Test (fun z => f (u*z+b)) := by
  intro z w
  apply (j _ _).trans
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul,k,one_mul]

theorem translated_mean (k : ‖u‖ = 1) (j : Winding.Test f) (b : ℂ) :
    |uniform (fun z => f (u*z+b)) - uniform f| ≤ ‖b‖ := by
  have a : Winding.Test (fun z => f (u*z)) := by
    simpa only [add_zero] using unit_test k j 0
  have q := circle_comparison (D := 1) (ε := ‖b‖) (unit_test k j b).cont a.cont
    (fun s => by
      rw [one_mul]
      exact (j _ _).trans_eq (by rw [add_sub_cancel_left]))
  rwa [one_mul,unit_mean k] at q

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.unit_mean
#print axioms LengthGrowth.TwoEnds.Motion.translated_mean
