import LengthGrowth.ActualFlow.ForceAngularSpeed
import LengthGrowth.ActualFlow.StripForceWindow

noncomputable section
open Set MeasureTheory Function
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow

private theorem force_slice_interpolation {P : ℝ} (hP : 0<P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f P) {s : ℝ} (hs : s∈Icc 0 P) :
    ∃ K : ℝ, 0≤K ∧ (f s)^2 ≤ (∫ x in 0..P, f x^2)/P + 2*K ∧
      K^4 ≤ (∫ x in 0..P, f x^2)^3*(∫ x in 0..P, deriv (deriv f) x^2) := by
  let g := deriv f
  let h := deriv g
  let D := ∫ x in 0..P,f x^2
  let J := ∫ x in 0..P,g x^2
  let Y := ∫ x in 0..P,h x^2
  let K := ∫ x in 0..P, |f x*g x|
  have cg : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp hf).2
  have ch : ContDiff ℝ ∞ h := (contDiff_infty_iff_deriv.mp cg).2
  have pg := actual_deriv_periodic hp (hf.differentiable (by simp))
  have ib := periodic_mul_integration_by_parts hf cg hp pg
  have fj := interval_integral_mul_sq_le hf.continuous ch.continuous hP.le
  have eqj : (∫ x in 0..P, f x*h x) = -J := by simpa [J,h,g,pow_two] using ib
  have jsq : J^2 ≤ D*Y := by simpa only [eqj,neg_sq] using fj
  have fk := interval_integral_mul_sq_le hf.continuous.abs cg.continuous.abs hP.le
  simp_rw [←abs_mul,sq_abs] at fk
  have ksq : K^2 ≤ D*J := fk
  have fourth : K^4 ≤ D^3*Y := by
    have a := mul_self_le_mul_self (sq_nonneg K) ksq
    have b := mul_le_mul_of_nonneg_left jsq (sq_nonneg D)
    nlinarith only [a,b]
  refine ⟨K,intervalIntegral.integral_nonneg hP.le (fun x _ => abs_nonneg _),?_,fourth⟩
  obtain ⟨z,hz,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hP.le)
    ((hf.continuous.pow 2).continuousOn)
  have ave := intervalIntegral.integral_mono_on (μ:=volume) hP.le (intervalIntegrable_const (c:=f z^2))
    ((hf.continuous.pow 2).intervalIntegrable 0 P) (fun x hx => mn hx)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at ave
  change P * f z ^ 2 ≤ D at ave
  have av : f z^2≤D/P := (le_div_iff₀ hP).mpr (by rwa [mul_comm])
  have hd (x:ℝ) : HasDerivAt (fun u => f u^2) (2*(f x*g x)) x := by
    convert! ((hf.differentiable (by simp) x).hasDerivAt.pow 2) using 1
    dsimp [g]
    ring
  have osc := interval_oscillation_le hd ((hf.continuous.mul cg.continuous).const_mul 2) hs hz
  have eqn (x:ℝ) : ‖2*(f x*g x)‖=2*|f x*g x| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  simp_rw [eqn,intervalIntegral.integral_const_mul] at osc
  have dif : f s^2-f z^2≤2*K := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using osc)
  linarith only [av,dif]

/-- Pointwise control of the material force from two actual slice integrals.
The auxiliary oscillation integral is independent of the material label. -/
theorem ForwardImmersion.material_force_slice_interpolation (c : ForwardImmersion) {t : ℝ}
    (ht : 0≤t) (u : ℝ) :
    ∃ K : ℝ, 0≤K ∧ (force (c.position t) u)^2 ≤ c.dissipation t/c.length t + 2*K ∧
      K^4 ≤ (c.dissipation t)^3*c.forceSecondMass t := by
  let p := c.regularPositionAt ht
  let F := force p.position
  let G := arcDerivative p.position F
  let H := arcDerivative p.position G
  let f := fun x => F (p.arclengthInverse x)
  have cF : ContDiff ℝ ∞ F := force_smooth p.smooth p.regular
  have cG : ContDiff ℝ ∞ G := arcDerivative_smooth p.smooth p.regular cF
  have cH : ContDiff ℝ ∞ H := arcDerivative_smooth p.smooth p.regular cG
  have cf : ContDiff ℝ ∞ f := cF.comp p.inverse_smooth
  have fp : Periodic f p.length := by
    intro x
    dsimp only [f,F]
    rw [p.inverse_add_length,force_periodic p.smooth p.regular p.periodic]
  have eqg : deriv f = fun x => G (p.arclengthInverse x) :=
    funext (deriv_comp_arclength_inverse p.inverse_hasDerivAt (cF.differentiable (by simp)))
  have eqh : deriv (deriv f) = fun x => H (p.arclengthInverse x) := by
    rw [eqg]
    exact funext (deriv_comp_arclength_inverse p.inverse_hasDerivAt (cG.differentiable (by simp)))
  let x := p.arclength u
  let v := toIcoMod p.length_pos 0 x
  have slab : v∈Icc 0 p.length := Ico_subset_Icc_self (toIcoMod_mem_Ico' p.length_pos x)
  obtain ⟨K,kp,osc,k4⟩ := force_slice_interpolation p.length_pos cf fp slab
  have wrap := fp.sub_zsmul_eq (x:=x) (toIcoDiv p.length_pos 0 x)
  rw [self_sub_toIcoDiv_zsmul] at wrap
  have val : f v = F u := wrap.trans (by dsimp [x,f]; rw [p.arclength_inverse_right])
  rw [val] at osc
  rw [eqh] at k4
  have eD := p.integral_comp_inverse (f:=fun z => F z^2) (cF.continuous.pow 2)
  have eY := p.integral_comp_inverse (f:=fun z => H z^2) (cH.continuous.pow 2)
  change F u^2 ≤ (∫ x in 0..p.length,F (p.arclengthInverse x)^2)/p.length+2*K at osc
  change K^4 ≤ (∫ x in 0..p.length,F (p.arclengthInverse x)^2)^3*
    (∫ x in 0..p.length,H (p.arclengthInverse x)^2) at k4
  rw [eD] at osc
  rw [eD,eY] at k4
  exact ⟨K,kp,osc,k4⟩

end LengthGrowth.ActualFlow
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.material_force_slice_interpolation
