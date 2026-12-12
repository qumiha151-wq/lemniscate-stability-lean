import LengthGrowth.ActualFlow.LoopMain

/-! Exponential control of the initial position error. After factoring out
exp(-R/128), both the front tail and the polynomially weighted truncation
tail tend to zero. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem position_envelope :
    ∀ᶠ R : ℝ in atTop, (8/10^10)*Real.exp (-(R-112)/8) +
      R*(R*((2/10^10)*Real.exp (-(R/8-112)/8))) ≤ Real.exp (-(1/128)*R) := by
  have h₁ : Tendsto (fun R : ℝ => R / (128/15)) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun R : ℝ => R / 128) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have e := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h₁).const_mul
    ((8/10^10)*Real.exp 14)).add
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h₂).const_mul
        (128^2*(2/10^10)*Real.exp 14))
  rw [mul_zero, mul_zero, add_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with R h
  simp only [Function.comp_apply, pow_zero, one_mul] at h
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (Real.exp_pos (-(1/128)*R)).le (le_of_lt h))
  rw [show -(R-112)/8 = 14 + -(R/(128/15)) + -(1/128)*R by ring,
    show -(R/8-112)/8 = 14 + -(R/128) + -(1/128)*R by ring]
  simp only [Real.exp_add]
  ring

theorem seed_position {a : Profile} (h : Matching.Front a) :
    ∀ᶠ R : ℝ in atTop, |position R (truncated a R)| ≤ Real.exp (-(1/128)*R) := by
  have hc : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  filter_upwards [eventually_ge_atTop (896:ℝ), position_envelope] with R hr he
  have hR : 1 ≤ R := by linarith
  have tri (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    have hs := abs_add_le y (x-y)
    rwa [add_comm y, sub_add_cancel] at hs
  refine (tri _ (position R a.k)).trans ?_
  exact (add_le_add (position_decay h (by linarith))
    ((position_lip hR (truncated_cont a R) hc).trans
      (mul_le_mul_of_nonneg_left (truncation_difference h hr) (by linarith)))).trans he

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.seed_position
