import LengthGrowth.ActualFlow.NormalGraphHessian

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.RectangularSpectrum

theorem energy_hessian_of_small_force {k : ℝ→ℝ} {P:ℝ} (hp:0≤P)
    (sm : ContDiff ℝ ∞ k) (per : Function.Periodic k P)
    (small : 400*(∫x in 0..P,forceResidual k x^2)≤(∫x in 0..P,k x^6)) :
    curvatureEnergyHessian k P≤-(1/80:ℝ)*(∫x in 0..P,k x^6) := by
  have cj := (contDiff_infty_iff_deriv.mp sm).2
  have cl := (contDiff_infty_iff_deriv.mp cj).2
  have cF : Continuous (forceResidual k) := cl.continuous.add ((sm.continuous.pow 3).div_const 2)
  have cS : Continuous (stressSquare k) := (cj.continuous.pow 2).add ((sm.continuous.pow 4).div_const 4)
  have m := sm.continuous.pow 6
  have q := cF.pow 2
  have v := (sm.continuous.pow 3).mul cF
  have h := cS.mul (sm.continuous.pow 2)
  have stress := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x=>(1/4:ℝ)*k x^6)
    (g:=fun x=>stressSquare k x*k x^2) hp ((m.const_mul _).intervalIntegrable ..)
    (h.intervalIntegrable ..) (fun x _ => by unfold stressSquare; nlinarith only [mul_nonneg (sq_nonneg (deriv k x)) (sq_nonneg (k x))])
  have mix := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x=>k x^3*forceResidual k x)
    (g:=fun x=>(1/40:ℝ)*k x^6+10*forceResidual k x^2) hp (v.intervalIntegrable ..)
    (((m.const_mul _).add (q.const_mul _)).intervalIntegrable ..)
    (fun x _ => by nlinarith only [sq_nonneg (k x^3-20*forceResidual k x)])
  rw [intervalIntegral.integral_add (f:=fun x=>(1/40:ℝ)*k x^6) (g:=fun x=>10*forceResidual k x^2)
    ((m.const_mul _).intervalIntegrable ..) ((q.const_mul _).intervalIntegrable ..)] at mix
  simp_rw [intervalIntegral.integral_const_mul] at stress mix
  rw [curvature_energy_hessian_residual sm per]
  linarith only [stress,mix,small]

theorem sixth_moment_lower {k:ℝ→ℝ} {P:ℝ} (hp:0<P) (ck:Continuous k) :
    (∫x in 0..P,k x^2)^3 ≤ P^2*(∫x in 0..P,k x^6) := by
  let A := (∫x in 0..P,k x^2)/P
  have am : A*P=∫x in 0..P,k x^2 := div_mul_cancel₀ _ hp.ne'
  have ap : 0≤A := div_nonneg (intervalIntegral.integral_nonneg hp.le fun x _=>sq_nonneg _) hp.le
  have cu := (ck.pow 2).const_mul (3*A^2)
  have cv := ck.pow 6
  have est := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x=>3*A^2*k x^2-2*A^3)
    (g:=fun x=>k x^6) hp.le ((cu.sub continuous_const).intervalIntegrable ..) (cv.intervalIntegrable ..)
    (fun x _=>by nlinarith only [mul_nonneg (sq_nonneg (k x^2-A)) (show 0≤k x^2+2*A by nlinarith only [sq_nonneg (k x),ap])])
  rw [intervalIntegral.integral_sub (f:=fun x=>3*A^2*k x^2) (g:=fun _=>2*A^3)
    (cu.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,←am] at est
  rw [←am]
  nlinarith only [mul_le_mul_of_nonneg_left est (sq_nonneg P)]

end LengthGrowth.ActualFlow.RectangularSpectrum

namespace LengthGrowth.ActualFlow.ForwardImmersion
open RectangularSpectrum
variable (c : ForwardImmersion)

def curvatureNormalEnergyHessian {t:ℝ} (ht:0≤t) : ℝ :=
  let p := c.regularPositionAt ht
  curvatureEnergyHessian p.closedFrenetCurve.curvature p.length

theorem physical_sixth_moment_control {t:ℝ} (ht:0≤t) :
    8*(c.energy t)^3≤(c.length t)^2*c.curvatureSixthMass t ∧
    (400*c.dissipation t≤c.curvatureSixthMass t →
      c.curvatureNormalEnergyHessian ht≤-(1/80:ℝ)*c.curvatureSixthMass t) := by
  let p := c.regularPositionAt ht
  let k := p.closedFrenetCurve.curvature
  have eqk : k = fun x=>curvature p.position (p.arclengthInverse x) :=
    funext p.closedFrenetCurve_curvature
  have sm : ContDiff ℝ ∞ k := by
    rw [eqk]
    exact (curvature_smooth p.smooth p.regular).comp p.inverse_smooth
  have ek : deriv k = p.closedFrenetCurve.curvature₁ := funext fun x=>(p.closedFrenetCurve.curvature_deriv x).deriv
  have el : deriv (deriv k)=p.closedFrenetCurve.curvature₂ := by
    rw [ek]
    exact funext fun x=>(p.closedFrenetCurve.curvature₁_deriv x).deriv
  have ef (x:ℝ) : forceResidual k x=p.closedFrenetCurve.force x := by
    rw [forceResidual,el]
    rfl
  have d : (∫x in 0..p.length, forceResidual k x^2)=c.dissipation t := by
    simp_rw [ef]
    exact p.closedFrenetCurve_dissipation
  have m : (∫x in 0..p.length,k x^6)=c.curvatureSixthMass t := by
    rw [eqk]
    exact p.integral_comp_inverse ((curvature_smooth p.smooth p.regular).continuous.pow 6)
  constructor
  · have e : (∫x in 0..p.length,k x^2)/2=c.energy t := p.closedFrenetCurve_energy
    have jensen := sixth_moment_lower p.length_pos sm.continuous
    rw [m] at jensen
    change 8*(c.energy t)^3≤p.length^2*c.curvatureSixthMass t
    rw [←e]
    linarith only [jensen]
  · intro small
    rw [←d,←m] at small
    have h := energy_hessian_of_small_force p.length_pos.le sm p.closedFrenetCurve.curvature_periodic small
    rw [m] at h
    exact h

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.physical_sixth_moment_control
