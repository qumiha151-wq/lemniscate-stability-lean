import LengthGrowth.Winding.Expansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Real (exp)
variable {L : ℝ → ℝ} {w c η : ℝ}

theorem times_exp (n : ℕ) (hη : 0 < η) :
    Tendsto (fun t : ℝ => t^n * exp (-η*t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => η*t) atTop atTop := tendsto_id.const_mul_atTop hη
  have hp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).div_const (η^n)
  rw [zero_div] at hp
  apply hp.congr'
  filter_upwards with t
  simp only [Function.comp_apply,mul_pow,neg_mul]
  field_simp

theorem length_top (hw : 0 < w) (hi : Tendsto (fun t : ℝ => L t - w*t) atTop (𝓝 c)) :
    Tendsto L atTop atTop := by
  have h : Tendsto (fun t : ℝ => w*t) atTop atTop := tendsto_id.const_mul_atTop hw
  exact (h.atTop_add hi).congr' (Eventually.of_forall fun t => by ring)

theorem error_decay (hη : 0 < η) (hi : Tendsto (fun t : ℝ => L t - w*t) atTop (𝓝 c))
    (B : ℝ) :
    Tendsto (fun t => L t * (B*exp (-η*t))) atTop (𝓝 0) ∧
    Tendsto (fun t => L t^2 * (B*exp (-η*t))) atTop (𝓝 0) := by
  have e₀ := times_exp 0 hη
  have e₁ := times_exp 1 hη
  have e₂ := times_exp 2 hη
  simp only [pow_zero,one_mul] at e₀
  simp only [pow_one] at e₁
  constructor
  · have t := ((hi.mul e₀).add (e₁.const_mul w)).const_mul B
    simp only [mul_zero,add_zero] at t
    exact t.congr' (Eventually.of_forall fun t => by ring)
  · have t := ((((hi.pow 2).mul e₀).add
      ((hi.mul e₁).const_mul (2*w))).add (e₂.const_mul (w^2))).const_mul B
    simp only [mul_zero,add_zero] at t
    exact t.congr' (Eventually.of_forall fun t => by ring)

theorem tail_limits (ht : Tendsto L atTop atTop) :
    Tendsto (fun t => tail (L t)) atTop (𝓝 0) ∧
    Tendsto (fun t => L t * tail (L t)) atTop (𝓝 0) := by
  constructor
  · simpa only [Function.comp_def,pow_zero,one_mul,tail] using
      (times_exp 0 (show (0:ℝ)<1/8 by norm_num)).comp ht
  · simpa only [Function.comp_def,pow_one,tail] using
      (times_exp 1 (show (0:ℝ)<1/8 by norm_num)).comp ht

theorem loss_limit {e : ℝ → ℝ} (C : ℝ) (ht : Tendsto L atTop atTop)
    (hε : Tendsto (fun t => L t^2 * e t) atTop (𝓝 0)) :
    Tendsto (fun t => loss C (L t) (e t)) atTop (𝓝 0) := by
  obtain ⟨he,hs⟩ := tail_limits ht
  have a := (((hε.const_mul 2).add (hs.const_mul (8*C))).const_mul
    (C+1)).add (he.const_mul (72*C))
  simp only [mul_zero,add_zero] at a
  exact a.congr' (Eventually.of_forall fun t => by unfold loss tolerance; ring)

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.length_top
#print axioms LengthGrowth.Winding.error_decay
#print axioms LengthGrowth.Winding.tail_limits
#print axioms LengthGrowth.Winding.loss_limit
