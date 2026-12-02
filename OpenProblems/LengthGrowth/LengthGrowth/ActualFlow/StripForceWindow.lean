import LengthGrowth.ActualFlow.ExpandingPhysicalWidth
import LengthGrowth.ActualFlow.SharpVirial
import LengthGrowth.ActualFlow.AbsoluteCurvatureCS
import LengthGrowth.ActualFlow.PointStress

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve

variable (c : ClosedFrenetCurve)

theorem one_le_dissipation_period_fifth : 1 ≤ c.dissipation*c.period^5 := by
  have ea := c.absoluteCurvature_sq_le
  have ep := c.one_le_absoluteCurvature
  have low : 1 ≤ 2*c.energy*c.period := by nlinarith
  have a := sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by positivity : 0 ≤ 2*c.energy*c.period)
  have h := mul_le_mul_of_nonneg_right c.sharp_virial (sq_nonneg c.period)
  have pi2 : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have b := mul_le_mul_of_nonneg_right pi2 (sq_nonneg (2*c.energy*c.period))
  nlinarith only [a.mpr low,h,b]

theorem strip_force_period : Function.Periodic c.force c.period := by
  intro s
  have per := LengthGrowth.periodic_actual_deriv c.curvature₁_periodic
    (fun y=>(c.curvature₁_deriv y).differentiableAt) s
  rw [(c.curvature₁_deriv _).deriv,(c.curvature₁_deriv _).deriv] at per
  simp only [force,per,c.curvature_periodic s]

theorem arc_force_square {a b : ℝ} (ab : a≤b) (len : b-a≤c.period) :
    (∫s in a..b,|c.force s|)^2 ≤ (b-a)*c.dissipation := by
  have h := LengthGrowth.interval_integral_mul_sq_le (f:=fun _:ℝ=>(1:ℝ))
    continuous_const c.force_continuous.abs ab
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sq_abs] at h
  have sub := intervalIntegral.integral_mono_interval (μ:=volume) (le_refl a) ab
    (show b≤a+c.period by linarith)
    (Filter.Eventually.of_forall (fun x=>sq_nonneg (c.force x)))
    ((c.force_continuous.pow 2).intervalIntegrable a (a+c.period))
  have pf : Function.Periodic (fun x=>c.force x^2) c.period := fun s=>congrArg (fun y:ℝ=>y^2) (c.strip_force_period s)
  rw [pf.intervalIntegral_add_eq a 0,zero_add] at sub
  exact h.trans (mul_le_mul_of_nonneg_left sub (sub_nonneg.mpr ab))

theorem stress_diff_le_arc {a b : ℝ} (ab : a≤b) :
    ‖c.stress b-c.stress a‖ ≤ ∫s in a..b,|c.force s| := by
  have cc : Continuous (fun s=>(c.force s:ℂ)*c.normal s) :=
    (Complex.continuous_ofReal.comp c.force_continuous).mul (continuous_const.mul c.tangent_continuous)
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>c.stress_deriv s) (cc.intervalIntegrable a b)]
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,c.normal_unit,mul_one] using
    intervalIntegral.norm_integral_le_integral_norm (f:=fun s=>(c.force s:ℂ)*c.normal s) ab

theorem small_force_window (small : c.dissipation < (1:ℝ)/2^160)
    {a b : ℝ} (ab : a≤b) (span : b-a≤131072) :
    (∫s in a..b,|c.force s|) ≤ (1:ℝ)/2^30 ∧ ‖c.stress b-c.stress a‖ ≤ (1:ℝ)/2^30 := by
  have lp : 131072 ≤ c.period := by
    by_contra! short
    have p := pow_le_pow_left₀ c.period_pos.le short.le 5
    have h := mul_le_mul_of_nonneg_left p c.dissipation_nonneg
    have g := mul_le_mul_of_nonneg_right small.le (by norm_num : 0≤(131072:ℝ)^5)
    linarith only [c.one_le_dissipation_period_fifth,h,g]
  have h := c.arc_force_square ab (span.trans lp)
  have cost := (mul_le_mul_of_nonneg_right span c.dissipation_nonneg).trans
    (mul_le_mul_of_nonneg_left small.le (by norm_num : (0:ℝ)≤131072))
  have bound : (∫s in a..b,|c.force s|) ≤ (1:ℝ)/2^30 := by
    by_contra! no
    have big := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)/2^30) no.le 2
    linarith only [big,h,cost]
  exact ⟨bound,(c.stress_diff_le_arc ab).trans bound⟩

theorem strip_support_anchor {z : ℂ} (uz : ‖z‖=1) {h : ℝ}
    (fit : ∀u, |(z*c.curve u).im-h|≤1) :
    ∃s : ℝ, (∀u, (z*c.curve u).re≤(z*c.curve s).re) ∧
      ∃u∈Icc s (s+4), 1≤8*|c.curvature u| := by
  let X := fun u=>(z*c.curve u).re
  let Y := fun u=>(z*c.curve u).im
  let V := fun u=>(z*c.tangent u).im
  have dx (u:ℝ) : HasDerivAt X (z*c.tangent u).re u :=
    reCLM.hasFDerivAt.comp_hasDerivAt u ((c.curve_deriv u).const_mul z)
  have dy (u:ℝ) : HasDerivAt Y (V u) u :=
    imCLM.hasFDerivAt.comp_hasDerivAt u ((c.curve_deriv u).const_mul z)
  have dv (u:ℝ) : HasDerivAt V (z*((c.curvature u:ℂ)*(I*c.tangent u))).im u :=
    imCLM.hasFDerivAt.comp_hasDerivAt u ((c.tangent_deriv u).const_mul z)
  have xc : Continuous X := continuous_iff_continuousAt.mpr fun u=>(dx u).continuousAt
  obtain ⟨s,_,mx⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr c.period_pos.le) xc.continuousOn
  have global (u:ℝ) : X u≤X s := by
    obtain ⟨v,hv,eq⟩ := c.periodic_representative c.curve_periodic u
    exact (show X v=X u from congrArg (fun x:ℂ=>(z*x).re) eq) ▸ mx hv
  have sup : IsLocalMax X s := Filter.Eventually.of_forall global
  have tip := sup.hasDerivAt_eq_zero (dx s)
  have norm := norm_mul z (c.tangent s)
  rw [uz,c.tangent_unit,one_mul] at norm
  have normSq := Complex.normSq_eq_norm_sq (z*c.tangent s)
  rw [norm,one_pow,Complex.normSq_apply,tip] at normSq
  have vert : |V s|=1 := by
    dsimp [V]
    nlinarith [sq_abs (z*c.tangent s).im,abs_nonneg (z*c.tangent s).im]
  have width : |Y (s+4)-Y s|≤2 := by
    obtain ⟨h1,h2⟩:=abs_le.mp (fit (s+4))
    obtain ⟨h3,h4⟩:=abs_le.mp (fit s)
    exact abs_le.mpr ⟨by dsimp [Y];linarith,by dsimp [Y];linarith⟩
  obtain ⟨v,hv,eq⟩:=exists_hasDerivAt_eq_slope Y V (show s<s+4 by linarith)
    (continuous_iff_continuousAt.mpr (fun u=>(dy u).continuousAt)).continuousOn (fun u _=>dy u)
  have vm : |V v| ≤ 1/2 := by
    rw [eq,abs_div,show s+4-s=4 by ring]
    norm_num
    linarith only [width]
  obtain ⟨w,hw,ew⟩:=exists_hasDerivAt_eq_slope V _ hv.1
    (continuous_iff_continuousAt.mpr (fun u=>(dv u).continuousAt)).continuousOn (fun u _=>dv u)
  refine ⟨s,global,w,⟨hw.1.le,(hw.2.trans hv.2).le⟩,?_⟩
  have jump := abs_sub_abs_le_abs_sub (V s) (V v)
  rw [abs_sub_comm (V s) (V v),vert] at jump
  have eq' := congrArg abs ((eq_div_iff (sub_pos.mpr hv.1).ne').mp ew)
  rw [abs_mul,abs_of_pos (sub_pos.mpr hv.1)] at eq'
  have bd : |(z*((c.curvature w:ℂ)*(I*c.tangent w))).im| ≤ |c.curvature w| := by
    exact (Complex.abs_im_le_norm _).trans (by simp [uz,c.tangent_unit])
  have prod := mul_le_mul bd (show v-s≤4 by linarith [hv.2]) (sub_nonneg.mpr hv.1.le) (abs_nonneg _)
  linarith only [jump,vm,eq',prod]

end LengthGrowth.ClosedFrenetCurve
