import LengthGrowth.TwoEnds.ProfileOffset

/-! # Both true lengths diverge and every fixed power of the full length preserves exponential decay -/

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

theorem span_top (x : Sources) :
    Tendsto (fun t => (D.span x t).1) atTop atTop ∧ Tendsto (fun t => (D.span x t).2) atTop atTop := by
  have p (u : ℝ) : Tendsto (lengthAt u a.w) atTop atTop := by
    have j := (tendsto_id (α := ℝ)).const_mul_atTop D.right.speed
    refine (j.atTop_add (tendsto_const_nhds (x := u))).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [lengthAt,max_eq_left ht,id_eq,add_comm]
  have q := D.span_limit x
  exact ⟨((p l).atTop_add q.fst_nhds).congr (fun _ => add_sub_cancel _ _),
    ((p m).atTop_add q.snd_nhds).congr (fun _ => add_sub_cancel _ _)⟩

theorem width_ratio (x : Sources) :
    Tendsto (fun t => (D.data x).width t/(η*t)) atTop (𝓝 (2*a.w/η)) := by
  obtain ⟨b,h⟩ := D.stride_limit x
  have k := (((h.div_atTop tendsto_id).add_const a.w).const_mul 2).div_const η
  rw [zero_add] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [id_eq,Neumann.Data.stride]
  have v := D.weight
  field_simp
  ring

theorem width_decay (x : Sources) (r : ℕ) :
    Tendsto (fun t => (D.data x).width t ^ r * exp (-η*t)) atTop (𝓝 0) := by
  have q := (tendsto_id (α := ℝ)).const_mul_atTop D.weight
  have h := ((D.width_ratio x).pow r).mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp q)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,neg_mul,← mul_assoc,← mul_pow,
    div_mul_cancel₀ _ (mul_pos D.weight ht).ne']

theorem error_limit (D : System a n R l m η C B) :
    Tendsto (fun t => exp (-η*t)/100) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α := ℝ)).const_mul_atTop D.weight)).div_const 100
  simpa only [Function.comp_def,id_eq,neg_mul,zero_div] using h

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.span_top
#print axioms LengthGrowth.TwoEnds.Motion.System.width_decay
