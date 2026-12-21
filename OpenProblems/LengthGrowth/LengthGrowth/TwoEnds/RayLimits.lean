import LengthGrowth.TwoEnds.ArmAverage

/-! # Both arms have the same limiting circle mean independently of their lengths -/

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

theorem Evolution.allowance_zero (e : D.Evolution x) (b : Accurate R a.w η C)
    {g : ℝ → ℝ} (j : ∀ t, g t = (D.span x t).1 ∨ g t = (D.span x t).2)
    (k : Tendsto g atTop atTop) (A : ℝ) :
    Tendsto (fun t => D.allowanceAt x A (g t) t) atTop (𝓝 0) := by
  have w := (((e.allowance D j).mul_const (A+2)).add
    ((tendsto_const_nhds (x := 72*A+4*π)).div_atTop k)).add (e.centre_limit D b).norm
  rw [zero_mul,zero_add,norm_zero,add_zero] at w
  exact w

theorem Evolution.arm_limits (e : D.Evolution x) (b : Accurate R a.w η C) (h : Winding.Test f) :
    Tendsto (fun t => D.armMean x t (D.span x t).1 f) atTop (𝓝 (uniform f)) ∧
    Tendsto (fun t => D.armMean x t (-(D.span x t).2) f) atTop (𝓝 (uniform f)) := by
  obtain ⟨A,p⟩ := round_end D.right.front
  have v := e.allowance_zero D b (fun t => .inl rfl) (D.span_top x).1 A
  have w := e.allowance_zero D b (fun t => .inr rfl) (D.span_top x).2 A
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [eventually_ge_atTop (0:ℝ), v.eventually (gt_mem_nhds he)] with t ht u
    have y := D.arm_error (e.rays D b p ht).1 (by norm_num) h
    rw [one_mul] at y
    rw [Real.dist_eq]
    exact y.trans_lt u
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (0:ℝ), w.eventually (gt_mem_nhds he)] with t ht u
  have y := D.arm_error (e.rays D b p ht).2 (by norm_num) h
  rw [neg_one_mul] at y
  rw [Real.dist_eq]
  exact y.trans_lt u

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.arm_limits
