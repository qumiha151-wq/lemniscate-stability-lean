import LengthGrowth.TwoEnds.ExponentialMemory

/-! # The moving left endpoint tends to height one in the fixed reflection axis -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

theorem Solution.elevation_limit (h : M.Solution)
    (k : Integrable (fun r => M.bendForce r 0 + 1/2) half) :
    Tendsto M.elevation atTop (𝓝 1) := by
  have p := ((forget_half.mul_const (exp (1/2))).const_sub 1).sub (forget_L1 k)
  rw [zero_mul,sub_zero,sub_zero] at p
  apply p.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have u : Continuous (fun r : ℝ => exp (r/2)) :=
    Real.continuous_exp.comp (continuous_id'.div_const _)
  have c : IntervalIntegrable (fun r => exp (r/2)*M.bendForce r 0) volume 1 t := by
    apply ContinuousOn.intervalIntegrable (u.continuousOn.mul ((h.force_at_zero M).mono _))
    rw [uIcc_of_le ht]
    exact fun r hr => zero_lt_one.trans_le hr.1
  simp only [mul_add]
  rw [intervalIntegral.integral_add c ((u.intervalIntegrable _ _).mul_const (1/2)),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_div _
      (by norm_num : (2:ℝ) ≠ 0),integral_exp,smul_eq_mul,elevation]
  have r : exp (-(t/2)) * exp (t/2) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linear_combination -r

end Data
end Neumann
open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem Evolution.height_limit (e : D.Evolution x) (b : Accurate R a.w η C) :
    Tendsto (D.data x).elevation atTop (𝓝 1) :=
  (e.fixed_interval D).elevation_limit _ (e.outer_force D b)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.elevation_limit
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.height_limit
