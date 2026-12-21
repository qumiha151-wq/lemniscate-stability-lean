import LengthGrowth.TwoEnds.OuterForce

/-! # Exponential convolution of an integrable forcing tends to zero -/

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

theorem forget_half :
    Tendsto (fun t : ℝ => exp (-(t/2))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))

theorem forget_L1 (h : Integrable u half) :
    Tendsto (fun t : ℝ => exp (-(t/2)) * ∫ s in (1:ℝ)..t, exp (s/2)*u s) atTop (𝓝 0) := by
  let g (t : ℝ) := (Ioc 1 t).indicator (fun s => exp (-(t/2)) * (exp (s/2)*u s))
  have v : Tendsto (fun t => ∫ s, g t s ∂half) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂half)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖u s‖) _ _ h.norm
    · filter_upwards with s
      by_cases hs : 1 < s
      · apply (show Tendsto (fun t => exp (-(t/2)) * (exp (s/2)*u s)) atTop (𝓝 0) by
          simpa only [zero_mul] using forget_half.mul_const (exp (s/2)*u s)).congr'
        filter_upwards [eventually_ge_atTop s] with t ht
        unfold g
        rw [indicator_of_mem (show s ∈ Ioc 1 t from ⟨hs,ht⟩)]
      apply tendsto_const_nhds.congr'
      filter_upwards with t
      unfold g
      rw [indicator_of_notMem (show s ∉ Ioc 1 t from fun z => hs z.1)]
    · filter_upwards with t
      exact ((aestronglyMeasurable_const.mul
        ((Real.continuous_exp.comp (continuous_id'.div_const _)).aestronglyMeasurable.mul
          h.aestronglyMeasurable)).indicator measurableSet_Ioc)
    · filter_upwards with t
      filter_upwards with s
      unfold g
      by_cases hs : s ∈ Ioc 1 t
      · rw [indicator_of_mem hs,← mul_assoc,← exp_add,norm_mul,
          Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (exp_le_one_iff.mpr (by linarith [hs.2]))
      rw [indicator_of_notMem hs,norm_zero]
      exact norm_nonneg _
  rw [integral_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have k : Ioc 1 t ⊆ Ioi 0 := fun _ hs => zero_lt_one.trans hs.1
  unfold g
  rw [integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le ht,half,Measure.restrict_restrict_of_subset k,integral_const_mul]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.forget_L1
