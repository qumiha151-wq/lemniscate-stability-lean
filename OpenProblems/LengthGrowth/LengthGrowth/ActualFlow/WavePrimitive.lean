import LengthGrowth.ActualFlow.ArcRemainder
import LengthGrowth.ActualFlow.WaveScalar
import LengthGrowth.ActualFlow.WaveAc

/-! Integration of the oscillating position error without differentiating the
perturbation. Only integrability of the perturbation is used. -/

noncomputable section
open MeasureTheory Set Filter Real
namespace LengthGrowth.RotatingFront.Rows.Join

def waveTerm (R : ℝ) (k f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - k x) * cosError (phase R k x) (phase R f x) -
    f x * (cos (phase R k x + phase R f x) - cos (phase R k x))

theorem wave_integrable {R : ℝ} {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : IntervalIntegrable f volume 0 R) :
    IntervalIntegrable (waveTerm R k f) volume 0 R := by
  have a : ContinuousOn (phase R k) (uIcc 0 R) := (phase_cont R hk).continuousOn
  have b := phase_continuous hf
  have c : ContinuousOn (fun x => 1 - k x) (uIcc 0 R) := continuousOn_const.sub hk.continuousOn
  exact (c.mul (cosError_cont a b)).intervalIntegrable.sub
    (hf.mul_continuousOn ((continuous_cos.comp_continuousOn (a.add b)).sub
      (continuous_cos.comp_continuousOn a)))

theorem sinError_ac {R : ℝ} {k f : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 R)
    (hf : IntervalIntegrable f volume 0 R) :
    AbsolutelyContinuousOnInterval (fun x => sinError (phase R k x) (phase R f x)) 0 R := by
  have a := phase_ac hk
  have b := phase_ac hf
  have u := ac_contraction (a.add b) sin abs_sin_sub_sin_le
  have v := ac_contraction a sin abs_sin_sub_sin_le
  have w := ac_contraction a cos abs_cos_sub_cos_le
  exact (u.sub v).sub (b.mul w)

theorem wave_integral {R : ℝ} (hR : 1 ≤ R) {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : IntervalIntegrable f volume 0 R) :
    remainder R k f = sinError (phase R k 0) (phase R f 0) +
      ∫ x in (0:ℝ)..R, waveTerm R k f x := by
  let C (x : ℝ) := cosError (phase R k x) (phase R f x)
  let S (x : ℝ) := sinError (phase R k x) (phase R f x)
  have ha : AbsolutelyContinuousOnInterval S 0 R :=
    sinError_ac (hk.intervalIntegrable 0 R) hf
  have hc : IntervalIntegrable C volume 0 R :=
    (cosError_cont (phase_cont R hk).continuousOn (phase_continuous hf)).intervalIntegrable
  have hd : (∫ x in (0:ℝ)..R, deriv S x) = ∫ x in (0:ℝ)..R, waveTerm R k f x - C x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [phase_deriv_ae hf] with x hx
    intro h
    rw [uIoc_of_le (zero_le_one.trans hR)] at h
    have hi : x ∈ uIcc 0 R := by
      rw [uIcc_of_le (zero_le_one.trans hR)]
      exact Ioc_subset_Icc_self h
    have d := (sinError_deriv (phase_deriv R hk x) (hx hi)).deriv
    unfold S
    rw [d, waveTerm]
    unfold C
    ring
  have hz : S R = 0 := by simp [S, phase, sinError]
  rw [ha.integral_deriv_eq_sub, hz, intervalIntegral.integral_sub (wave_integrable hk hf) hc] at hd
  change (∫ x in (0:ℝ)..R, C x) = S 0 + ∫ x in (0:ℝ)..R, waveTerm R k f x
  linarith

#print axioms sinError_ac
#print axioms wave_integrable
#print axioms wave_integral

end LengthGrowth.RotatingFront.Rows.Join
