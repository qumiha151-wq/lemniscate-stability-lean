import LengthGrowth.Threshold.Excursions

/-! # Transport and drift of the first moment of signed curvature -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I) (l : ℂ →L[ℝ] ℝ)

def current (t u : ℝ) := l (c.position t u) *
    (curvature (c.position t) u * speed (c.position t) u)
def boundary (a t u : ℝ) :=
    l (c.position t u) * c.velocityGradientNormal t u +
      (force (c.position t) u - 2*a) * l (tangent (c.position t) u)
def drag (a t u : ℝ) :=
    2 * (force (c.position t) u - a) * curvature (c.position t) u *
      l (normal (c.position t) u) * speed (c.position t) u

theorem metric {t : ℝ} (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (fun x => curvature (c.position x) u * speed (c.position x) u)
      (deriv (c.velocityGradientNormal t) u) t := by
  have h := joint_smooth_time_hasDerivAt c.time_open
    (f := fun x => curvature (c.position x)) c.curvature_joint_smooth ht u
  have g := joint_smooth_time_hasDerivAt c.time_open
    (f := fun x => speed (c.position x)) c.speed_joint_smooth ht u
  exact (h.mul g).congr_deriv (by linarith only [c.curvature_metric_time_identity ht u])

theorem boundary_smooth {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    ContDiff ℝ ∞ (boundary c l a t) := by
  have s := c.position_slice_smooth ht
  have r := c.immersion t ht
  have b := joint_smooth_space_slice (f := c.velocityGradientNormal)
    c.velocityGradientNormal_joint_smooth ht
  exact ((l.contDiff.comp s).mul b).add (((force_smooth s r).sub contDiff_const).mul
    (l.contDiff.comp (tangent_smooth s r)))

theorem boundary_loop {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    boundary c l a t c.period = boundary c l a t 0 := by
  have s := c.position_slice_smooth ht
  have r := c.immersion t ht
  have p := c.periodic t ht
  have q : Function.Periodic (boundary c l a t) c.period := by
    intro u
    unfold boundary
    rw [p u,c.velocityGradientNormal_periodic ht u,force_periodic s r p u,tangent_periodic s p u]
  simpa using q 0

/-- Exact first moment law for signed curvature. The free scalar a may
be chosen separately on every time slice. -/
theorem balance (hf : c.IsNormalFEF) {t : ℝ} (ht : t ∈ I) (a u : ℝ) :
    deriv (fun x => current c l x u) t =
      deriv (boundary c l a t) u - drag c l a t u := by
  have s := c.position_slice_smooth ht
  have r := c.immersion t ht
  have y := (l.hasFDerivAt.comp_hasDerivAt t (hf t ht u)).mul (metric c ht u)
  have b := joint_smooth_space_slice (f := c.velocityGradientNormal)
    c.velocityGradientNormal_joint_smooth ht
  have d1 := (l.hasFDerivAt.comp_hasDerivAt u (position_hasDerivAt s r u)).mul
    ((b.differentiable (by simp) u).hasDerivAt)
  have d2 := ((((force_smooth s r).differentiable (by simp) u).hasDerivAt).sub_const
    (2*a)).mul (l.hasFDerivAt.comp_hasDerivAt u (tangent_hasDerivAt s r u))
  rw [show deriv (fun x => current c l x u) t = _ from y.deriv,
    show deriv (boundary c l a t) u = _ from (d1.add d2).deriv]
  simp only [Function.comp_apply,neg_mul,map_neg,← Complex.real_smul,map_smul,smul_eq_mul,
    drag,(c.arcTurn_frameRate hf ht u).1,arcDerivative]
  have p := speed_pos r u
  field_simp
  ring

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I) (l : ℂ →L[ℝ] ℝ)

def moment (t : ℝ) := ∫ u in (0:ℝ)..c.period, current c l t u

theorem drag_cont {t : ℝ} (ht : t ∈ I) (a : ℝ) : Continuous (drag c l a t) := by
  have s := c.position_slice_smooth ht
  have r := c.immersion t ht
  exact (((continuous_const.mul ((force_smooth s r).continuous.sub continuous_const)).mul
    (curvature_smooth s r).continuous).mul
      (l.continuous.comp (normal_smooth s r).continuous)).mul (speed_smooth s r).continuous

theorem moment_deriv (hf : c.IsNormalFEF) {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    HasDerivAt (moment c l) (-(∫ u in (0:ℝ)..c.period, drag c l a t u)) t := by
  have h := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=c.period)
    (F := current c l) c.time_open
    (((l.contDiff.comp_contDiffOn c.joint_smooth).mul
      (c.curvature_joint_smooth.mul c.speed_joint_smooth)).of_le (by simp)) ht
  apply h.congr_deriv
  have sm := boundary_smooth c l ht a
  have b := (contDiff_infty_iff_deriv.mp sm).2.continuous
  simp_rw [balance c l hf ht a]
  rw [intervalIntegral.integral_sub (b.intervalIntegrable _ _)
    ((drag_cont c l ht a).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (sm.differentiable (by simp) x).hasDerivAt) (b.intervalIntegrable _ _),
    boundary_loop c l ht,sub_self,zero_sub]

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ)

def coordinate := moment c.interior l
def influence (t : ℝ) := 2 * ‖l‖ * Real.sqrt (U c t * error c t)

theorem time_law (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    HasDerivAt (coordinate c l)
      (-(∫ u in (0:ℝ)..c.period, drag c.interior l a t u)) t :=
  moment_deriv _ _ (c.interior_isNormalFEF hf) ht a

theorem drag_integral {t : ℝ} (ht : 0 < t) (a : ℝ) :
    |∫ u in (0:ℝ)..c.period, drag c.interior l a t u| ≤
    2*‖l‖ * (∫ s in (0:ℝ)..(profile c ht.le).period,
      |(profile c ht.le).curvature s*((profile c ht.le).force s - a)|) := by
  let p := c.regularPositionAt ht.le
  let g := fun u => |curvature p.position u * (force p.position u - a)|
  have cc : Continuous g := ((curvature_smooth p.smooth p.regular).continuous.mul
    ((force_smooth p.smooth p.regular).continuous.sub continuous_const)).abs
  have e : (∫ s in (0:ℝ)..(profile c ht.le).period,
      |(profile c ht.le).curvature s*((profile c ht.le).force s - a)|) =
      ∫ u in (0:ℝ)..p.period, g u * speed p.position u := by
    simp only [profile,PeriodicRegularPosition.closedFrenetCurve_period,
      PeriodicRegularPosition.closedFrenetCurve_curvature,
      PeriodicRegularPosition.closedFrenetCurve_force]
    exact p.integral_comp_inverse cc
  rw [e,←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs c.period_pos.le).trans
  apply intervalIntegral.integral_mono_on c.period_pos.le
    ((drag_cont c.interior l ht a).abs.intervalIntegrable _ _)
    (((cc.mul (speed_smooth p.smooth p.regular).continuous).const_mul _).intervalIntegrable _ _)
  intro u _
  let N := normal p.position u
  have h : |l N| ≤ ‖l‖ := by
    simpa only [N,Real.norm_eq_abs,normal_unit p.regular,mul_one] using l.le_opNorm N
  change |2*(force p.position u-a)*curvature p.position u*l N * speed p.position u| ≤ _
  simp only [Pi.mul_apply,g,abs_mul,abs_of_pos (speed_pos p.regular u),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have j := mul_le_mul_of_nonneg_left h (show 0 ≤
    2*|force p.position u-a| * |curvature p.position u| * speed p.position u by
      positivity [speed_pos p.regular u])
  linarith only [j]

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ)

theorem influence_bound (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    c.length t^3 * |deriv (coordinate c l) t| ≤ influence c l t := by
  let p := profile c ht.le
  let m := mean c t
  have h := drag_integral c l ht (m^3/2)
  have cs : (∫ s in (0:ℝ)..p.period, |p.curvature s*(p.force s-m^3/2)|) ≤
      Real.sqrt (2*c.energy t) * Real.sqrt (Shape.velocity p m) := by
    have e : (∫ s in (0:ℝ)..p.period, p.curvature s^2) = 2*c.energy t := by
      have b : p.energy = c.energy t := (c.regularPositionAt ht.le).closedFrenetCurve_energy
      rw [←b,ClosedFrenetCurve.energy]
      ring
    rw [←e]
    exact interval_integral_abs_mul_le p.curvature_continuous
      (p.force_continuous.sub continuous_const) p.period_pos.le
  have h1 := h.trans (mul_le_mul_of_nonneg_left cs (by positivity))
  rw [(time_law c l hf ht (m^3/2)).deriv,abs_neg]
  have ep := c.energy_pos ht.le
  have vp := Shape.velocity_nonneg p m
  have lp := c.length_pos ht.le
  have q : c.length t^3 * (Real.sqrt (2*c.energy t) * Real.sqrt (Shape.velocity p m))
      ≤ Real.sqrt (U c t * error c t) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt vp,
      error,dif_pos ht.le,U_id]
    change _ ≤ 2*c.energy t*c.length t *
      (c.length t^5*(Shape.second p+Shape.velocity p m))
    linarith only [mul_nonneg (show 0 ≤ 2*c.energy t*c.length t^6 by positivity)
      (Shape.second_nonneg p)]
  unfold influence
  apply (mul_le_mul_of_nonneg_left h1 (pow_nonneg lp.le 3)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left q (by positivity)

theorem speed_limit (hf : c.IsNormalFEF) (hu : Minimal c) :
    Tendsto (fun t => c.length t^3 * |deriv (coordinate c l) t|) atTop (𝓝 0) := by
  have a := (((show Tendsto (U c) atTop (𝓝 (K c^2)) from hu).mul
    (error_limit c hf hu)).sqrt).const_mul (2*‖l‖)
  rw [mul_zero,Real.sqrt_zero,mul_zero] at a
  apply squeeze_zero' _ _ a
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (pow_nonneg (c.length_pos ht.le).le _) (abs_nonneg _)
  · exact (eventually_gt_atTop 0).mono fun _ ht => influence_bound c l hf ht

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ)

theorem length_above (hf : c.IsNormalFEF) (hu : Minimal c) :
    ∀ᶠ t in atTop, model 1 t ≤ c.length t := by
  have a : 1 < K c^2 := by
    have f := turn_floor c hu
    nlinarith only [f,Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have b : 2 < 2*K c^4 := by nlinarith only [a,sq_nonneg (K c^2-1)]
  filter_upwards [(limit_of_product c hf hu).eventually_const_lt b,
    eventually_gt_atTop 0] with t he ht
  apply (pow_le_pow_iff_left₀ (model_pos one_pos ht).le (c.length_pos ht.le).le
    (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [model_fourth one_pos ht,one_pow,div_one]
  exact ((lt_div_iff₀ ht).mp he).le

theorem length_large (hf : c.IsNormalFEF) (hu : Minimal c) :
    Tendsto c.length atTop atTop :=
  tendsto_atTop_mono' atTop (length_above c hf hu)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2/1^2)))

theorem drift (hf : c.IsNormalFEF) (hu : Minimal c) :
    Tendsto (fun t => coordinate c l t / c.length t) atTop (𝓝 0) := by
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt (coordinate c l) (deriv (coordinate c l) x) x :=
    (time_law c l hf hx 0).differentiableAt.hasDerivAt
  let Y := model 1
  have dy (x : ℝ) (hx : 0 < x) : HasDerivAt Y (1/(2*Y x^3)) x := by
    simpa only [Y,one_pow,mul_one] using model_deriv one_pos hx
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_order.mpr
  refine ⟨fun _ a => Eventually.of_forall (fun _ => a.trans_le (abs_nonneg _)),?_⟩
  intro ε he
  have v := (speed_limit c l hf hu).eventually_lt_const (show 0 < ε/4 by positivity)
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((v.and (length_above c hf hu)).and
    (eventually_gt_atTop 0))
  have sp := (hs _ le_rfl).2
  have a := (tendsto_const_nhds.div_atTop (a:=|coordinate c l s|)
    (length_large c hf hu)).eventually_lt_const (half_pos he)
  filter_upwards [a,eventually_gt_atTop s] with t ht hts
  have tp := sp.trans hts
  obtain ⟨x,hx,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (coordinate c l)
    (deriv (coordinate c l)) hts
    (fun _ hu => (d _ (sp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => d _ (sp.trans hu.1)) Y _
    (fun _ hu => (dy _ (sp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => dy _ (sp.trans hu.1))
  have xp := sp.trans hx.1
  have yx : 0 < Y x := model_pos one_pos xp
  have ym : Y s ≤ Y t := Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hts.le (by norm_num)) (by norm_num)
  have yl : Y t ≤ c.length t := (hs t hts.le).1.2
  obtain ⟨h1,h2⟩ := (hs x hx.1.le).1
  have h3 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ yx.le h2 3)
    (abs_nonneg _)).trans_lt h1
  have h4 : |coordinate c l t - coordinate c l s| ≤ ε/2*c.length t := by
    have e := congrArg abs eq
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ym),abs_mul,abs_of_pos (by positivity :
      0 < 1/(2*Y x^3))] at e
    field_simp at e
    have u := mul_le_mul_of_nonneg_left h3.le (sub_nonneg.mpr ym)
    have l1 : Y t-Y s ≤ c.length t :=
      (sub_le_self _ (model_pos one_pos sp).le).trans yl
    linarith only [e,u,mul_le_mul_of_nonneg_left l1 he.le]
  have lt := c.length_pos tp.le
  rw [Function.comp_apply,abs_div,abs_of_pos lt,div_lt_iff₀ lt]
  linarith only [h4,(div_lt_iff₀ lt).mp ht,abs_add_le (coordinate c l t-coordinate c l s)
    (coordinate c l s),show |coordinate c l t-coordinate c l s+coordinate c l s| =
      |coordinate c l t| by rw [sub_add_cancel]]

end Center

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Center.balance
#print axioms LengthGrowth.Threshold.Center.moment_deriv
#print axioms LengthGrowth.Threshold.Center.drag_integral
#print axioms LengthGrowth.Threshold.Center.speed_limit
#print axioms LengthGrowth.Threshold.Center.drift
