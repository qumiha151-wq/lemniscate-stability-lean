import LengthGrowth.ActualFlow.ScaleLoad
import LengthGrowth.ActualFlow.ScaleMain

/-! The scalar first correction integrates an exponentially localized
endpoint error. Its total variation is uniformly small in the starting length. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

def firstLength (a : Profile) (R t : ℝ) :=
  ∫ s in (0:ℝ)..t, lengthRate a (lengthAt R a.w s) 0 0

theorem firstLength_zero (a : Profile) (R : ℝ) : firstLength a R 0 = 0 := by
  rw [firstLength,intervalIntegral.integral_same]

private theorem base_rate (a : Profile) (L : ℝ) :
    lengthRate a L 0 0 = -(Quarter.G (truncated a L) L + a.w) := by
  rw [lengthRate,driftEnd,restore_zero_length,add_zero,add_zero]
  ring

theorem firstLength_rate_cont {a : Profile} (hw : 0 < a.w) {R : ℝ} (hr : 1 ≤ R) :
    Continuous (fun t => lengthRate a (lengthAt R a.w t) 0 0) := by
  have hc := length_cont R a.w
  have hp (t : ℝ) : 1 ≤ lengthAt R a.w t :=
    hr.trans (le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right _ _)))
  simp_rw [base_rate]
  exact (((truncated_G_cont a hc hp).comp (continuous_id.prodMk hc)).add continuous_const).neg

theorem firstLength_deriv {a : Profile} (hw : 0 < a.w) {R : ℝ} (hr : 1 ≤ R) (t : ℝ) :
    HasDerivAt (firstLength a R) (lengthRate a (lengthAt R a.w t) 0 0) t := by
  have hc := firstLength_rate_cont hw hr
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem firstLength_rate_bound {a : Profile} (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 ≤ t →
      |lengthRate a (lengthAt R a.w t) 0 0| ≤
        M * Real.exp (-(1/128)*R) * Real.exp (-(a.w/128)*t) := by
  obtain ⟨D,hD,hd⟩ := truncated_speed ha
  refine ⟨D*128,by positivity,fun R hr t ht => ?_⟩
  have hl : 1 ≤ R+a.w*t := hr.trans (le_add_of_nonneg_right (mul_nonneg hw.le ht))
  rw [base_rate,abs_neg,lengthAt,max_eq_left ht]
  have he : 1+(R+a.w*t) ≤ 128*Real.exp ((R+a.w*t)/128) := by
    linarith [Real.add_one_le_exp ((R+a.w*t)/128)]
  refine (hd _ hl).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hD.le)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc D, mul_assoc (D*128),← Real.exp_add,mul_assoc (D*128),← Real.exp_add]
  congr 2
  ring

theorem firstLength_integrable {a : Profile} (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun t => |lengthRate a (lengthAt R a.w t) 0 0|) half ∧
      (∫ t, |lengthRate a (lengthAt R a.w t) 0 0| ∂half) ≤ C * Real.exp (-(1/128)*R) := by
  obtain ⟨M,hM,hm⟩ := firstLength_rate_bound ha hw
  have hc : 0 < a.w/128 := by positivity
  refine ⟨M/(a.w/128),by positivity,fun R hr => ?_⟩
  have hi : Integrable (fun t => M * Real.exp (-(1/128)*R) * Real.exp (-(a.w/128)*t))
      half := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  have he : ∀ᵐ t ∂half, |lengthRate a (lengthAt R a.w t) 0 0| ≤
      M * Real.exp (-(1/128)*R) * Real.exp (-(a.w/128)*t) :=
    half_pos.mono fun t ht => hm R hr t ht.le
  have hu : Integrable (fun t => |lengthRate a (lengthAt R a.w t) 0 0|) half := by
    apply hi.mono' (firstLength_rate_cont hw hr).abs.aestronglyMeasurable
    simpa only [Real.norm_eq_abs,abs_abs] using he
  refine ⟨hu,(integral_mono_ae hu hi he).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc),mul_zero,Real.exp_zero]
  ring

theorem firstLength_bound {a : Profile} (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 0 ≤ t →
      |firstLength a R t| ≤ C * Real.exp (-(1/128)*R) := by
  obtain ⟨C,hC,hc⟩ := firstLength_integrable ha hw
  refine ⟨C,hC,fun R hr t ht => ?_⟩
  obtain ⟨hi,hb⟩ := hc R hr
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans (le_trans ?_ hb)
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => hx.1)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.firstLength_zero
#print axioms LengthGrowth.RotatingFront.Rows.Join.firstLength_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.firstLength_rate_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.firstLength_integrable
#print axioms LengthGrowth.RotatingFront.Rows.Join.firstLength_bound
