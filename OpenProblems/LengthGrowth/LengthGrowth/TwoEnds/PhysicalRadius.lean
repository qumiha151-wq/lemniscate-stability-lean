import LengthGrowth.TwoEnds.ReflectionAverage

/-! # Uniform radius after conversion to the physical dilation -/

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

variable {Z : ℝ → ℝ → ℝ}

open LengthGrowth.Winding

theorem radius_factor (ht : 0 ≤ t) :
    loopScale (t+1) / dilation t ≤ loopScale 1 := by
  rw [loopScale_eq (add_nonneg ht zero_le_one),loopScale_eq zero_le_one,dilation,
    ← Real.div_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Real.exp_pos 2).le ht]

theorem Trajectory.radius (h : D.Trajectory x Z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t, 0 ≤ t → ∀ z,
      ‖Winding.position (afterOne ((D.data x).mx Z)) (afterOne ((D.data x).my Z)) t z /
        (dilation t:ℂ)‖ ≤ A := by
  obtain ⟨A,_,b⟩ := h.toEvolution.arc_disk D h.accurate
  refine ⟨max 1 (A*loopScale 1),le_max_left _ _,?_⟩
  intro t ht z
  let M := D.data x
  let p := Winding.position (M.mx Z) (M.my Z) (t+1) z
  have q : ‖p / (loopScale (t+1):ℂ)‖ ≤ A :=
    (congrArg norm (M.physical_locus Z (t+1) z)).le.trans
      (M.full_bound _ (b _ (loopClock_ge (add_nonneg ht zero_le_one))) _)
  have e : ‖p/(dilation t:ℂ)‖ = ‖p/(loopScale (t+1):ℂ)‖ * (loopScale (t+1) / dilation t) := by
    rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (dilation_pos ht),abs_of_pos (loopScale_pos _)]
    have k := loopScale_pos (t+1)
    field_simp
  exact le_max_of_le_right (e.le.trans
    (mul_le_mul q (radius_factor ht) (div_nonneg (loopScale_pos _).le (dilation_pos ht).le)
      ((norm_nonneg _).trans q)))

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.radius
