import LengthGrowth.TwoEnds.CircleMotion

/-! # A quantitative arclength test estimate on either arm -/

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
variable {f : ℂ → ℝ}

def armMean (x : Sources) (t r : ℝ) (f : ℂ → ℝ) := ∫ z in (0:ℝ)..1, f (D.arm x t r z)

def allowanceAt (x : Sources) (A r t : ℝ) :=
  r * (exp (-η*t)/100) * (A+2) + (72*A+4*π)/r + ‖D.centre x t‖

theorem arm_error (v : D.FrontRay x t A δ r) (d : δ*δ = 1) (h : Winding.Test f) :
    |D.armMean x t (δ*r) f - uniform f| ≤ D.allowanceAt x A r t := by
  let M := D.data x
  let q := D.ray x t (δ*r)
  let u := M.bearing t δ q
  let c := D.centre x t
  have k := M.bearing_norm t d q
  let g (z : ℂ) := f (u*z+c)
  have a := v.average (unit_test k h c)
  have y (z : ℝ) : M.bearing t δ q * M.rayPlace t δ q z + c = D.arm x t (δ*r) z := by
    rw [M.recover_ray t d q,show q 0 = D.arcIndex x t 0 from D.ray_start x t _,
      show M.locus t (D.arcIndex x t 0) = c by rfl,sub_add_cancel]
    rfl
  change r * |(∫ z in (0:ℝ)..1, f (M.bearing t δ q*M.rayPlace t δ q z+c)) -
    uniform g| ≤ _ at a
  simp_rw [y] at a
  apply (abs_sub_le _ (uniform g) _).trans
  refine add_le_add ?_ (translated_mean k h c)
  rw [← mul_le_mul_iff_right₀ v.pos]
  exact a.trans_eq (by have p := v.pos; field_simp; ring)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.arm_error
