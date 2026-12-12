import SolitonClassification.CrossingWindow
import SolitonClassification.TurnBandScalar

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.CrossingSeries
open LowBending.ClosedFrenetCurve LowBending.ClosedFrenetCurve.ZeroTurnScalar

theorem tail_lower {a b : ℝ} (bp : 0 ≤ b) (ba : b ≤ a) (ap : a < π)
    (cb : cos b = -0.573) :
    4/(3*0.82)*(√(-cos a-0.573))^3 ≤ 2*∫ t in b..a, √(cos t-cos a) := by
  let w := fun t => √(cos t-cos a)
  let f := fun t => -(w t)^3
  let g := fun t => 3/2 * sin t * w t
  have cw : Continuous w := by unfold w; fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo b a) : HasDerivAt f (g t) t := by
    have cp : 0 < cos t - cos a := sub_pos.mpr
      (cos_lt_cos_of_nonneg_of_le_pi (bp.trans ht.1.le) ap.le ht.2)
    have wp : 0 < w t := sqrt_pos.mpr cp
    have d := (((((hasDerivAt_cos t).sub_const (cos a)).sqrt cp.ne').pow 3)).neg
    apply d.congr_deriv
    unfold g w
    field_simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ba cf.continuousOn df
    (cg.intervalIntegrable ..)
  have endval : f a - f b = (√(-cos a-0.573))^3 := by
    simp only [f,w,cb,sub_self,sqrt_zero,zero_pow (by decide : (3:ℕ)≠0)]
    rw [show (-0.573:ℝ)-cos a = -cos a-0.573 by ring]
    ring
  rw [endval] at eq
  have cg' : Continuous (fun t => (3/2*0.82)*w t) := continuous_const.mul cw
  have upper : (∫t in b..a,g t) ≤ ∫t in b..a,(3/2*0.82)*w t := by
    apply intervalIntegral.integral_mono_on ba (cg.intervalIntegrable ..) (cg'.intervalIntegrable ..)
    intro t ht
    have ct := cos_le_cos_of_nonneg_of_le_pi bp (ht.2.trans ap.le) ht.1
    have st : sin t ≤ 0.82 := by
      nlinarith only [ct,cb,sin_sq_add_cos_sq t,sq_nonneg (cos t+0.573),sq_nonneg (sin t-0.82)]
    exact mul_le_mul_of_nonneg_right (by linarith only [st]) (sqrt_nonneg _)
  rw [intervalIntegral.integral_const_mul] at upper
  change _ ≤ 2*∫ t in b..a,w t
  linarith only [upper,eq]

/-- Once a returning arc has been reduced to the weighted variation inequality,
two tangents to the elliptic action control its entire span and its endpoint turn. -/
theorem crossing_window {a σ : ℝ} (ha : π/2 < a) (ap : a < π) (hs : 0 ≤ σ) (sa : σ ≤ a)
    (action : 2*zeroTurnAction a + 2*(∫ t in σ..a, √(cos t-cos a)) ≤ 3*√(π*(-cos a))) :
    0.573 < -cos σ ∧ -cos σ ≤ -cos a ∧ -cos a < 0.73 := by
  let m := sin (a/2)^2
  have a0 : 0 < a := by linarith [pi_pos]
  have arc : zeroTurnAction a = (2*√2*m)*ellipticIntegral m :=
    ClosedSimilarity.ZeroTurnCalibration.half_angle_substitution a0 ap
  rw [arc] at action
  have hm : 2*m=1+ -cos a := by
    have h := cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at h
    unfold m
    linarith only [h,sin_sq_add_cos_sq (a/2)]
  have a1 : -cos a < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi a0.le le_rfl ap
    rw [cos_pi] at h
    linarith
  have ax : 0 < -cos a := neg_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [pi_pos]))
  have wc : Continuous (fun t => √(cos t-cos a)) := by fun_prop
  refine weighted_crossing_window (tail:=2*(∫ t in σ..a, √(cos t-cos a))) ax a1 hm
    (neg_le_neg (cos_le_cos_of_nonneg_of_le_pi hs ap.le sa)) ?_ ?_ (by linarith only [action])
  · exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg sa (fun _ _ => sqrt_nonneg _))
  intro l u
  obtain ⟨b,hb,cb⟩ := intermediate_value_Icc' sa continuous_cos.continuousOn
    (show (-0.573:ℝ) ∈ Icc (cos a) (cos σ) from ⟨by linarith,by linarith⟩)
  have h := tail_lower (hs.trans hb.1) hb.2 ap cb
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (wc.intervalIntegrable σ b) (wc.intervalIntegrable b a)
  have pos : 0 ≤ ∫t in σ..b, √(cos t-cos a) :=
    intervalIntegral.integral_nonneg hb.1 (fun _ _ => sqrt_nonneg _)
  linarith only [add,h,pos]

end ClosedSimilarity.CrossingSeries
#print axioms ClosedSimilarity.CrossingSeries.crossing_window
