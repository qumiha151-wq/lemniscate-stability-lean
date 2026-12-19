import OneTurnFlow.Frame

/-! # An integrated bound on the actual second derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


def deviation (p : ClosedFrenetCurve) (S : ℝ) : ℝ → ℂ := unitCurve p-circle p S
def bendingError (p : ClosedFrenetCurve) (S : ℝ) :=
  ∫ x in (0:ℝ)..1,‖iteratedDeriv 2 (deviation p S) x‖^2

variable (p : ClosedFrenetCurve) {S x : ℝ}

theorem deviation_d (sn : S≠0) : deriv (deviation p S)=unitT p-circleT p S := by
  funext x
  exact ((unit_d p x).sub (circle_d p S x sn)).deriv

theorem deviation_dd (sn : S≠0) (x : ℝ) :
    iteratedDeriv 2 (deviation p S) x=
      (unitK p x:ℂ)*(Complex.I*unitT p x)-(S:ℂ)*(Complex.I*circleT p S x) := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,deviation_d p sn]
  exact ((unitT_d p x).sub (circleT_d p S x)).deriv

theorem deviation_dd_c (sn : S≠0) : Continuous (iteratedDeriv 2 (deviation p S)) := by
  have ct := continuous_iff_continuousAt.mpr (fun x => (unitT_d p x).continuousAt)
  have cr := continuous_iff_continuousAt.mpr (fun x => (circleT_d p S x).continuousAt)
  have ck := unitK_c p
  rw [funext (deviation_dd p sn)]
  fun_prop

theorem deviation_dd_bound (h : (∫ s in (0:ℝ)..p.period,p.curvature s)=S)
    (sn : S≠0) (hx : x∈Icc (0:ℝ) 1) :
    ‖iteratedDeriv 2 (deviation p S) x‖^2 ≤ 2*(S-unitK p x)^2+2*S^2*excess p S := by
  have e : iteratedDeriv 2 (deviation p S) x=
      (S:ℂ)*(Complex.I*(unitT p x-circleT p S x))-
      (↑(S-unitK p x):ℂ)*(Complex.I*unitT p x) := by
    rw [deviation_dd p sn,Complex.ofReal_sub];ring
  rw [e]
  have a := norm_sub_le ((S:ℂ)*(Complex.I*(unitT p x-circleT p S x)))
      ((↑(S-unitK p x):ℂ)*(Complex.I*unitT p x))
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,unitT_norm,
    one_mul,mul_one] at a
  have b := a.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (tangent_error p h hx) (abs_nonneg S)) _)
  have u := pow_le_pow_left₀ (norm_nonneg _) b 2
  have i : (|S| * √(excess p S))^2=S^2*excess p S := by
    rw [mul_pow,sq_abs,sq_sqrt (excess_nn p h)]
  nlinarith only [u,i,sq_abs (S-unitK p x),sq_nonneg (|S| * √(excess p S)-|S-unitK p x|)]

theorem bendingError_le (h : (∫ s in (0:ℝ)..p.period,p.curvature s)=S)
    (sn : S≠0) : bendingError p S ≤ (2+2*S^2)*excess p S := by
  have a := deviation_dd_c p sn
  have b := unitK_c p
  have h₁ : Continuous (fun x => 2*(S-unitK p x)^2) := by fun_prop
  have j := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x =>
    ‖iteratedDeriv 2 (deviation p S) x‖^2) (g:=fun x => 2*(S-unitK p x)^2+2*S^2*excess p S)
    zero_le_one (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop) (fun _ hx => deviation_dd_bound p h sn hx)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,scaled_error p S h,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,one_mul] at j
  rw [bendingError,add_mul]
  exact j

end OneTurnFlow

#print axioms OneTurnFlow.bendingError_le
