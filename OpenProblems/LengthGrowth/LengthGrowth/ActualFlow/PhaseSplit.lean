import LengthGrowth.ActualFlow.PhaseCap

noncomputable section
open Set
namespace LengthGrowth.PhaseLimit

theorem split_integral {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    (∫ v in (0:ℝ)..1, splitCost k (v*x)) = cap k x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [splitCost,cap]
  have hc : Continuous (fun v : ℝ => v*cap k (v*x)) :=
    continuous_id.mul ((cap_continuous hk).comp (continuous_id.mul continuous_const))
  have hD : ∀ v ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => u*cap k (u*x)) (splitCost k (v*x)) v := by
    intro v hv
    have hp := mul_pos hv.1 h
    have hd := (cap_derivatives hk hp).1.comp v ((hasDerivAt_id' v).mul_const x)
    apply ((hasDerivAt_id' v).mul hd).congr_deriv
    simp only [Function.comp_apply, one_mul, splitCost, slope]
    congr 1
    have hp' := Real.sqrt_pos.mpr hp
    have hv' := hv.1
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  have hi : Continuous (fun v : ℝ => splitCost k (v*x)) :=
    (cost_continuous hk).comp (continuous_id.mul continuous_const)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hc.continuousOn hD (hi.intervalIntegrable _ _)

/-- The chord crossing a marked point costs no more on average than the
two exposed one-sided chords. The two vectors may point in opposite directions. -/
theorem split_crossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 ≤ k) (a b : E) :
    (∫ v in (0:ℝ)..1, splitCost k ‖v • a + (1-v) • b‖) ≤ cap k ‖a‖ + cap k ‖b‖ := by
  have c₁ : Continuous (fun v : ℝ => splitCost k (v*‖a‖)) :=
    (cost_continuous hk).comp (continuous_id.mul continuous_const)
  have c₂ : Continuous (fun v : ℝ => splitCost k ((1-v)*‖b‖)) :=
    (cost_continuous hk).comp ((continuous_const.sub continuous_id).mul continuous_const)
  have c₃ : Continuous (fun v : ℝ => splitCost k ‖v • a + (1-v) • b‖) :=
    (cost_continuous hk).comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)).norm
  calc
    _ ≤ ∫ v in (0:ℝ)..1, (splitCost k (v*‖a‖) + splitCost k ((1-v)*‖b‖)) := by
      apply intervalIntegral.integral_mono_on zero_le_one (c₃.intervalIntegrable ..)
        ((c₁.add c₂).intervalIntegrable ..)
      intro v hv
      apply (cost_mono hk (norm_add_le _ _)).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hv.1,Real.norm_of_nonneg (sub_nonneg.mpr hv.2)]
      exact cost_subadd hk (mul_nonneg hv.1 (norm_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hv.2) (norm_nonneg _))
    _ = _ := by
      rw [intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
        split_integral hk (norm_nonneg _)]
      have e := intervalIntegral.integral_comp_sub_left (fun v => splitCost k (v*‖b‖))
        (a := (0:ℝ)) (b := 1) 1
      rw [e]
      simpa using congrArg (fun r => cap k ‖a‖ + r) (split_integral hk (norm_nonneg b))

end LengthGrowth.PhaseLimit
#print axioms LengthGrowth.PhaseLimit.split_crossing
