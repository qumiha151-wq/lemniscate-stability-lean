import LengthGrowth.ActualFlow.ArcRemainder

/-! Stability of the endpoint position in the curvature L¹ norm and
the smallness of both exponentially decaying endpoint errors. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

theorem eventual_small {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ R : ℝ in atTop, (8/10^10)*Real.exp (-(R-112)/8) +
      R*(R*((2/10^10)*Real.exp (-(R/8-112)/8))) ≤ ρ/(2*R) := by
  have lim : Tendsto (fun R : ℝ => ((8/10^10)*Real.exp (-(R-112)/8) +
      R*(R*((2/10^10)*Real.exp (-(R/8-112)/8)))) * (2*R)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun R : ℝ => R / 8) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have h₂ : Tendsto (fun R : ℝ => R / 64) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have e := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h₁).const_mul
      (16*(8/10^10)*Real.exp 14)).add
        (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h₂).const_mul
          (2*64^3*(2/10^10)*Real.exp 14))
    rw [mul_zero,mul_zero,add_zero] at e
    refine e.congr fun R => ?_
    simp only [Function.comp_apply]
    rw [show -(R-112)/8 = 14 + -(R/8) by ring,
      show -(R/8-112)/8 = 14 + -(R/64) by ring,Real.exp_add,Real.exp_add]
    ring
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (gt_mem_nhds hp)] with R hR h
  exact (le_div_iff₀ (by positivity : 0 < 2 * R)).mpr (le_of_lt h)

theorem position_lip {R : ℝ} (hR : 1 ≤ R) {f k : ℝ → ℝ} (hf : Continuous f)
    (hk : Continuous k) : |position R f - position R k| ≤ R * massNorm R (f-k) := by
  have h₁ := (Real.continuous_cos.comp (phase_cont R hf)).intervalIntegrable
    (μ := volume) 0 R
  have h₂ := (Real.continuous_cos.comp (phase_cont R hk)).intervalIntegrable
    (μ := volume) 0 R
  have hp := zero_le_one.trans hR
  simp only [Function.comp_def] at h₁ h₂
  rw [position,position,← intervalIntegral.integral_sub h₁ h₂,← Real.norm_eq_abs,
    show R * massNorm R (f-k) = massNorm R (f-k) * |R-0| by
      rw [sub_zero,abs_of_nonneg hp,mul_comm]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hu := uIoc_subset_uIcc hx
  have hi : x ∈ Icc 0 R := (uIcc_of_le hp) ▸ hu
  rw [Real.norm_eq_abs]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← phase_sub_integrable (hf.intervalIntegrable 0 R) (hk.intervalIntegrable 0 R) hu]
  exact phase_bound hR ((hf.sub hk).intervalIntegrable 0 R) hi

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.eventual_small
#print axioms LengthGrowth.RotatingFront.Rows.Join.position_lip
