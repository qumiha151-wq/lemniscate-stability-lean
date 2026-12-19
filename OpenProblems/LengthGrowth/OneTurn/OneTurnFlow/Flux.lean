import OneTurnFlow.Circularity

/-! # Centroid drift as a defect integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (p : ClosedFrenetCurve) (l : ℂ →L[ℝ] ℝ) {S s : ℝ}

def multiplier (p : ClosedFrenetCurve) (l : ℂ →L[ℝ] ℝ) (s : ℝ) :=
  p.curvature s*l (centerVec p s)+l (p.normal s)

def drift (p : ClosedFrenetCurve) (l : ℂ →L[ℝ] ℝ) :=
  (∫ s in (0:ℝ)..p.period,multiplier p l s*p.force s)/p.period

theorem multiplier_c : Continuous (multiplier p l) :=
  (p.curvature_continuous.mul (l.continuous.comp (center_c p))).add (l.continuous.comp (normal_c p))

theorem multiplier_bound (lc : ∀ z,|l z| ≤ ‖z‖)
    (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) (hs : s∈Icc 0 p.period) :
    |multiplier p l s| ≤ √(excess p S)+|errorK p S s| := by
  have e : p.period*multiplier p l s=l (radiusError p S s)-errorK p S s*l (centerVec p s) := by
    rw [multiplier,radiusError,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,errorK]
    ring
  have pn := p.period_pos
  apply le_of_mul_le_mul_left _ pn
  rw [←abs_of_pos pn,←abs_mul,e,abs_of_pos pn]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have i := (lc (radiusError p S s)).trans (radius_bound p h hs)
  have j := (lc (centerVec p s)).trans (center_bound p hs)
  linarith only [i,mul_le_mul_of_nonneg_left j (abs_nonneg (errorK p S s))]

theorem multiplier_sq (lc : ∀ z,|l z| ≤ ‖z‖)
    (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) :
    (∫ x in (0:ℝ)..p.period,multiplier p l x^2) ≤ 4*p.period*excess p S := by
  have ce := err_c p S
  have cm := multiplier_c p l
  have i := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun x => multiplier p l x^2) (g:=fun x => 2*excess p S+2*errorK p S x^2)
    p.period_pos.le (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop) (by
      intro x hx
      have a := pow_le_pow_left₀ (abs_nonneg _) (multiplier_bound p l lc h hx) 2
      nlinarith only [a,sq_abs (multiplier p l x),sq_abs (errorK p S x),
        sq_sqrt (excess_nn p h),sq_nonneg (√(excess p S)-|errorK p S x|)])
  rw [intervalIntegral.integral_add (f:=fun _ => 2*excess p S) (g:=fun x => 2*errorK p S x^2)
    (continuous_const.intervalIntegrable ..) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    err_sq p h,sub_zero,smul_eq_mul] at i
  linarith only [i]

theorem drift_sq (lc : ∀ z,|l z| ≤ ‖z‖)
    (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) :
    (drift p l)^2*p.period ≤ 4*excess p S*p.dissipation := by
  have b := interval_integral_mul_sq_le (multiplier_c p l) p.force_continuous p.period_pos.le
  have nn : 0 ≤ p.dissipation :=
    intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun x => sq_nonneg (p.force x))
  have q := mul_le_mul_of_nonneg_right (multiplier_sq p l lc h) nn
  unfold ClosedFrenetCurve.dissipation at q ⊢
  rw [drift,div_pow]
  field_simp [p.period_pos.ne']
  rw [div_le_iff₀ p.period_pos]
  linarith only [q,b]

/-- The integral of force times the normal vanishes by periodicity of
the elastic stress. This cancels the leading translational mode. -/
theorem force_normal_zero : (∫ x in (0:ℝ)..p.period,p.force x*l (p.normal x))=0 := by
  have i (x : ℝ) : HasDerivAt (fun s => l (p.stress s)) (p.force x*l (p.normal x)) x := by
    apply (l.hasFDerivAt.comp_hasDerivAt x (p.stress_deriv x)).congr_deriv
    rw [←Complex.real_smul,map_smul,smul_eq_mul]
  have n := p.force_continuous.mul (l.continuous.comp (normal_c p))
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => i x) (n.intervalIntegrable 0 p.period)
  have e := p.stress_periodic 0
  rw [zero_add] at e
  simpa only [e,sub_self,Function.comp_apply] using q

theorem flux_identity :
    (∫ s in (0:ℝ)..p.period,
      (p.curvature s*l (p.curve s)-l (p.normal s))*p.force s) =
      p.period*drift p l+l p.arclengthCentroid*
        (∫ s in (0:ℝ)..p.period,p.curvature s*p.force s) := by
  have cf := p.force_continuous
  have cm := multiplier_c p l
  have cn := normal_c p
  have ck := p.curvature_continuous
  have e (s : ℝ) :
      (p.curvature s*l (p.curve s)-l (p.normal s))*p.force s =
      multiplier p l s*p.force s+l p.arclengthCentroid*(p.curvature s*p.force s)-
      2*(p.force s*l (p.normal s)) := by
    rw [multiplier,centerVec,map_sub];ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f:=fun s =>
    multiplier p l s*p.force s+l p.arclengthCentroid*(p.curvature s*p.force s))
      (g:=fun s => 2*(p.force s*l (p.normal s)))
      (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_add (f:=fun s => multiplier p l s*p.force s)
      (g:=fun s => l p.arclengthCentroid*(p.curvature s*p.force s))
      (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,force_normal_zero,
    mul_zero,sub_zero,drift,mul_div_cancel₀ _ p.period_pos.ne']

end OneTurnFlow

#print axioms OneTurnFlow.multiplier_bound
#print axioms OneTurnFlow.drift_sq
#print axioms OneTurnFlow.force_normal_zero
#print axioms OneTurnFlow.flux_identity
