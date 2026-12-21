import LengthGrowth.TwoEnds.CentreEstimate

/-! # The central cut converges to the origin in fixed coordinates -/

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

theorem Evolution.allowance (e : D.Evolution x) {f : ℝ → ℝ}
    (h : ∀ t, f t = (D.span x t).1 ∨ f t = (D.span x t).2) :
    Tendsto (fun t => f t * (exp (-η*t)/100)) atTop (𝓝 0) := by
  have v : Tendsto (fun t => (D.data x).width t * (exp (-η*t)/100)) atTop (𝓝 0) := by
    simpa only [pow_one,zero_div,mul_div_assoc] using (D.width_decay x 1).div_const 100
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
  · intro t
    obtain ⟨u,w⟩ := e.coupled.positive t
    dsimp only
    rcases h t with a|a <;> rw [a] <;> positivity
  intro t
  obtain ⟨u,w⟩ := e.coupled.positive t
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [D.width_eq]
  rcases h t with a|a <;> rw [a] <;> linarith

theorem Evolution.centre_limit (e : D.Evolution x) (b : Accurate R a.w η C) :
    Tendsto (D.centre x) atTop (𝓝 0) := by
  obtain ⟨A,p⟩ := round_end D.right.front
  have v := (e.allowance D (f := fun t => (D.span x t).2) (fun t => .inr rfl)).mul_const (A+2)
  have u : Tendsto (fun t => Winding.tail (D.span x t).2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Winding.tail,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((D.span_top x).2.const_mul_atTop (by norm_num : (0:ℝ) < 1/8))
  have y := (v.add (u.const_mul (9*A))).add (((e.height_limit D b).sub_const 1).abs)
  rw [zero_mul,mul_zero,add_zero,sub_self,abs_zero,add_zero] at y
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact e.centre_estimate D b p ht

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.centre_limit
