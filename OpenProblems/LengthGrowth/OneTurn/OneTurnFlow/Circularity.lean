import OneTurnFlow.Asymptotic

/-! # A zero-mean primitive for the circularity defect -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


/-- Oscillation about the mean costs at most one period of total variation. -/
theorem mean_bound {L : ℝ} (lp : 0 < L) {f g : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (mean : (∫ x in (0:ℝ)..L,f x)=0) {s : ℝ} (hs : s∈Icc 0 L) :
    ‖f s‖ ≤ (∫ x in (0:ℝ)..L,‖g x‖) := by
  have cf := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => f s-f x) (a:=0) (b:=L)
    (C:=(∫ x in (0:ℝ)..L,‖g x‖)) (by
      intro x hx
      rw [uIoc_of_le lp.le] at hx
      exact interval_oscillation_le hd cg hs ⟨hx.1.le,hx.2⟩)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
    (cf.intervalIntegrable ..),intervalIntegral.integral_const,mean,sub_zero,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_of_pos lp,mul_comm _ L] at b
  exact le_of_mul_le_mul_left b lp

variable (p : ClosedFrenetCurve) {S s : ℝ}

def centerVec (p : ClosedFrenetCurve) (s : ℝ) := p.curve s - p.arclengthCentroid
def excess (p : ClosedFrenetCurve) (S : ℝ) := 2*p.energy*p.period-S^2
def errorK (p : ClosedFrenetCurve) (S s : ℝ) := S-p.period*p.curvature s
def radiusError (p : ClosedFrenetCurve) (S s : ℝ) :=
  S • centerVec p s + p.period • p.normal s

theorem center_d (s : ℝ) : HasDerivAt (centerVec p) (p.tangent s) s :=
  (p.curve_deriv s).sub_const _
theorem center_c : Continuous (centerVec p) :=
  continuous_iff_continuousAt.mpr (fun x => (center_d p x).continuousAt)
theorem normal_c : Continuous p.normal :=
  continuous_iff_continuousAt.mpr (fun x => (p.normal_deriv x).continuousAt)
theorem err_c (S : ℝ) : Continuous (errorK p S) :=
  continuous_const.sub (p.curvature_continuous.const_mul _)

theorem center_zero : (∫ x in (0:ℝ)..p.period,centerVec p x)=0 := by
  have cf : Continuous p.curve :=
    continuous_iff_continuousAt.mpr (fun x => (p.curve_deriv x).continuousAt)
  unfold centerVec
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,
    ClosedFrenetCurve.arclengthCentroid,smul_smul,mul_inv_cancel₀ p.period_pos.ne',one_smul,sub_self]

theorem center_bound (hs : s∈Icc 0 p.period) : ‖centerVec p s‖ ≤ p.period := by
  have a := mean_bound p.period_pos (center_d p) p.tangent_continuous (center_zero p) hs
  simpa only [p.tangent_unit,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using a

theorem normal_zero : (∫ x in (0:ℝ)..p.period,p.normal x)=0 := by
  unfold ClosedFrenetCurve.normal
  rw [intervalIntegral.integral_const_mul,p.tangent_integral_zero,mul_zero]

theorem radius_zero (S : ℝ) : (∫ x in (0:ℝ)..p.period,radiusError p S x)=0 := by
  have a := center_c p
  have b := normal_c p
  unfold radiusError
  rw [intervalIntegral.integral_add (f:=fun t => S • centerVec p t)
      (g:=fun t => p.period • p.normal t) ((a.const_smul S).intervalIntegrable ..)
      ((b.const_smul p.period).intervalIntegrable ..),intervalIntegral.integral_smul,
    intervalIntegral.integral_smul,center_zero,normal_zero,smul_zero,smul_zero,add_zero]

theorem radius_d (S s : ℝ) :
    HasDerivAt (radiusError p S) (errorK p S s • p.tangent s) s := by
  apply (((center_d p s).const_smul S).add ((p.normal_deriv s).const_smul p.period)).congr_deriv
  simp only [errorK,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem err_sq (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) :
    (∫ x in (0:ℝ)..p.period,errorK p S x^2) = p.period*excess p S := by
  have ck := p.curvature_continuous
  have e (x : ℝ) : errorK p S x^2 = S^2-2*S*p.period*p.curvature x+
      p.period^2*p.curvature x^2 := by unfold errorK;ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (f:=fun x => S^2-2*S*p.period*p.curvature x)
      (g:=fun x => p.period^2*p.curvature x^2) (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      ((ck.const_mul _).intervalIntegrable ..),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h,smul_eq_mul,
    excess,ClosedFrenetCurve.energy]
  ring

theorem excess_nn (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) :
    0 ≤ excess p S := by
  apply nonneg_of_mul_nonneg_right _ p.period_pos
  rw [←err_sq p h]
  exact intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun _ => sq_nonneg _)

theorem err_L1 (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) :
    (∫ x in (0:ℝ)..p.period,|errorK p S x|) ≤ p.period*√(excess p S) := by
  have lp := p.period_pos
  have b := interval_integral_mul_sq_le (err_c p S).abs
    (continuous_const (y:=(1:ℝ))) lp.le
  simp only [mul_one,sq_abs,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    err_sq p h] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (excess_nn p h)]
  linarith only [b]

theorem radius_bound (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S)
    (hs : s∈Icc 0 p.period) : ‖radiusError p S s‖ ≤ p.period*√(excess p S) := by
  have w := mean_bound p.period_pos (radius_d p S)
    (show Continuous (fun t => errorK p S t • p.tangent t) from
      (err_c p S).smul p.tangent_continuous) (radius_zero p S) hs
  simp only [norm_smul,p.tangent_unit,mul_one,Real.norm_eq_abs] at w
  exact w.trans (err_L1 p h)

end OneTurnFlow

#print axioms OneTurnFlow.center_bound
#print axioms OneTurnFlow.err_sq
#print axioms OneTurnFlow.err_L1
#print axioms OneTurnFlow.radius_bound
