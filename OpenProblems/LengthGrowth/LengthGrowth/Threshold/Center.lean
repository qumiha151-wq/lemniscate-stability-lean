import LengthGrowth.Threshold.Moment

/-! # Convergence about a fixed ambient origin -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
variable (p : ClosedFrenetCurve) (l : ℂ →L[ℝ] ℝ)

/-- The center of the instantaneous comparison circle times the
signed turn. This vanishes identically on a circle about the origin. -/
def axis (m s : ℝ) := (↑(m*p.period):ℂ) * p.curve s + (p.period:ℂ) * p.normal s
def variation (m : ℝ) := p.period * (∫ s in (0:ℝ)..p.period, (p.curvature s-m)^2)

theorem axis_deriv (m s : ℝ) :
    HasDerivAt (axis p m) (↑(p.period*(m-p.curvature s))*p.tangent s) s := by
  apply (((p.curve_deriv s).const_mul (↑(m*p.period):ℂ)).add
    ((p.normal_deriv s).const_mul (p.period:ℂ))).congr_deriv
  push_cast
  ring

theorem axis_period (m : ℝ) : Function.Periodic (axis p m) p.period := by
  intro s
  simp only [axis,ClosedFrenetCurve.normal,p.curve_periodic s,p.tangent_periodic s]

theorem axis_half (m s : ℝ) :
    2 * ‖axis p m s - axis p m 0‖ ≤ p.period * Real.sqrt (variation p m) := by
  obtain ⟨z,hz,e⟩ := (axis_period p m).exists_mem_Ico p.period_pos s 0
  rw [zero_add] at hz
  have loop : axis p m p.period = axis p m 0 := by simpa using axis_period p m 0
  have h : Continuous (fun s => ↑(p.period*(m-p.curvature s))*p.tangent s) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.sub p.curvature_continuous))).mul p.tangent_continuous
  have a := Shape.closed_path h (axis_deriv p m) loop
    (show z ∈ Icc 0 p.period from ⟨hz.1,hz.2.le⟩)
  rw [e]
  apply a.trans
  simp only [norm_mul,p.tangent_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p.period_pos,abs_sub_comm m]
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ p.period_pos.le
  apply Real.le_sqrt_of_sq_le
  have h1 : Continuous (fun x => |p.curvature x-m|) :=
    (p.curvature_continuous.sub continuous_const).abs
  simpa [variation] using
    interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ))) h1 p.period_pos.le

theorem axis_spread (m s z : ℝ) :
    ‖axis p m s - axis p m z‖ ≤ p.period * Real.sqrt (variation p m) := by
  have h := dist_triangle (axis p m s) (axis p m 0) (axis p m z)
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev (axis p m 0)] at h
  linarith only [h,axis_half p m s,axis_half p m z]

theorem k_normal :
    (∫ s in (0:ℝ)..p.period, l (p.normal s)*p.curvature s) = 0 := by
  have d (s : ℝ) : HasDerivAt (fun x => l (p.tangent x)) (l (p.normal s)*p.curvature s) s := by
    apply (l.hasFDerivAt.comp_hasDerivAt s (p.tangent_deriv s)).congr_deriv
    rw [← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  have cn : Continuous p.normal :=
    continuous_iff_continuousAt.mpr fun x => (p.normal_deriv x).continuousAt
  have p0 : p.tangent p.period = p.tangent 0 := by simpa using p.tangent_periodic 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (((l.continuous.comp cn).mul p.curvature_continuous).intervalIntegrable 0 p.period),
    p0,sub_self]

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
variable (p : ClosedFrenetCurve) (l : ℂ →L[ℝ] ℝ)

def mark := ∫ s in (0:ℝ)..p.period, l (p.curve s)*p.curvature s

theorem axis_integral {m : ℝ}
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period) (z : ℝ) :
    (∫ s in (0:ℝ)..p.period, (l (axis p m s) - l (axis p m z))*p.curvature s) =
    m*p.period*(mark p l - l (axis p m z)) := by
  have a : Continuous p.curve :=
    continuous_iff_continuousAt.mpr (fun x => (p.curve_deriv x).continuousAt)
  have b : Continuous p.normal :=
    continuous_iff_continuousAt.mpr (fun x => (p.normal_deriv x).continuousAt)
  have k := p.curvature_continuous
  have q := l.continuous
  calc
    _ = ∫ s in (0:ℝ)..p.period, (m*p.period)*(l (p.curve s)*p.curvature s) +
          p.period*(l (p.normal s)*p.curvature s) - l (axis p m z)*p.curvature s := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [axis,map_add,←Complex.real_smul,map_smul,smul_eq_mul]
      ring
    _ = _ := by
      simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
        [intervalIntegral.integral_add,intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul,k_normal p l,h,mark]
      ring

theorem mark_bound {m : ℝ}
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period) (z : ℝ) :
    |m*p.period*(mark p l - l (axis p m z))| ≤
      ‖l‖ * (p.period*Real.sqrt (variation p m)) * Real.sqrt (2*p.energy*p.period) := by
  have k := p.curvature_continuous
  have a : Continuous (axis p m) :=
    continuous_iff_continuousAt.mpr fun s => (axis_deriv p m s).continuousAt
  have e (s : ℝ) : |l (axis p m s) - l (axis p m z)| ≤
      ‖l‖*(p.period*Real.sqrt (variation p m)) := by
    rw [←map_sub,←Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (axis_spread p m s z) (norm_nonneg _))
  have r : (∫ s in (0:ℝ)..p.period, |p.curvature s|) ≤ Real.sqrt (2*p.energy*p.period) := by
    apply Real.le_sqrt_of_sq_le
    rw [ClosedFrenetCurve.energy,show 2*((∫ s in (0:ℝ)..p.period,p.curvature s^2)/2) =
      (∫ s in (0:ℝ)..p.period,p.curvature s^2) by ring]
    simpa using interval_integral_mul_sq_le k.abs (continuous_const (y:=(1:ℝ))) p.period_pos.le
  rw [←axis_integral p l h z]
  apply (intervalIntegral.abs_integral_le_integral_abs p.period_pos.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left r (by positivity [p.period_pos]))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on p.period_pos.le
    ((((l.continuous.comp a).sub continuous_const).mul k).abs.intervalIntegrable _ _)
    ((k.abs.const_mul _).intervalIntegrable _ _)
  intro s _
  change |(l (axis p m s) - l (axis p m z))*p.curvature s| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (e s) (abs_nonneg _)

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ)

theorem mark_eq {t : ℝ} (ht : 0 ≤ t) :
    mark (profile c ht) l = coordinate c l t := by
  let p := c.regularPositionAt ht
  have h := p.integral_comp_inverse ((l.continuous.comp p.smooth.continuous).mul
    (curvature_smooth p.smooth p.regular).continuous)
  unfold mark
  simp only [profile,PeriodicRegularPosition.closedFrenetCurve_period,
    PeriodicRegularPosition.closedFrenetCurve_curvature]
  apply h.trans
  apply intervalIntegral.integral_congr
  intro u _
  change l (p.position u) * curvature p.position u * ActualFlow.speed p.position u =
    l (p.position u) * (curvature p.position u * ActualFlow.speed p.position u)
  ring

def cap (t : ℝ) :=
  |coordinate c l t / c.length t| +
    ‖l‖ * Real.sqrt (deficit c t) * Real.sqrt (U c t) / |K c|

theorem cap_bound (hf : c.IsNormalFEF) (hn : K c ≠ 0) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    |l (axis (profile c ht) (mean c t) s)| / c.length t ≤ cap c l t := by
  have q := mark_bound _ l (turn c hf ht) s
  have h : (profile c ht).energy = c.energy t := (c.regularPositionAt ht).closedFrenetCurve_energy
  have d : variation (profile c ht) (mean c t) = deficit c t := spread_at c hf ht
  have lp := c.length_pos ht
  have hp := abs_pos.mpr hn
  rw [mark_eq c l ht,d,period,mean,div_mul_cancel₀ _ lp.ne',h,←U_id,abs_mul] at q
  let y := l (axis (profile c ht) (mean c t) s)
  have b : |coordinate c l t-y| ≤ ‖l‖*(c.length t*Real.sqrt (deficit c t)) *
      Real.sqrt (U c t)/|K c| := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact q
  have r : |y| ≤ |coordinate c l t| + |coordinate c l t-y| := by
    rw [add_comm]
    simpa only [sub_zero,abs_sub_comm y] using abs_sub_le y (coordinate c l t) 0
  unfold cap
  rw [abs_div,abs_of_pos lp]
  calc
    _ ≤ (|coordinate c l t|+‖l‖*(c.length t*Real.sqrt (deficit c t))*Real.sqrt (U c t)/
        |K c|)/c.length t := div_le_div_of_nonneg_right (r.trans (add_le_add le_rfl b)) lp.le
    _ = _ := by field_simp

theorem cap_limit (hf : c.IsNormalFEF) (hu : Minimal c) :
    Tendsto (cap c l) atTop (𝓝 0) := by
  have ha : Tendsto (U c) atTop (𝓝 (K c^2)) := hu
  have hd : Tendsto (deficit c) atTop (𝓝 0) := by
    have v := ha.sub_const (K c ^2)
    rw [sub_self] at v
    exact v
  have h := ((drift c l hf hu).abs).add
    (((hd.sqrt.const_mul ‖l‖).mul ha.sqrt).div_const |K c|)
  rw [Real.sqrt_zero,mul_zero,zero_mul,zero_div,abs_zero,zero_add] at h
  exact h

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion)

def Fixed (ε t : ℝ) : Prop :=
  ∀ ht : 0 ≤ t, ∀ s, ‖(↑(K c):ℂ) * (profile c ht).curve s +
    (c.length t:ℂ) * (profile c ht).normal s‖ < ε * c.length t

theorem fixed_limit (hf : c.IsNormalFEF) (hu : Minimal c) :
    ∀ ε > 0, ∀ᶠ t in atTop, Fixed c ε t := by
  intro ε he
  have a := (cap_limit c Complex.reCLM hf hu).add (cap_limit c Complex.imCLM hf hu)
  rw [add_zero] at a
  filter_upwards [a.eventually_lt_const he] with t hv ht s
  let y := axis (profile c ht) (mean c t) s
  have z : ‖y‖ / c.length t < ε := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im y)
      (c.length_pos ht).le) ?_
    rw [add_div]
    exact lt_of_le_of_lt (add_le_add (cap_bound c Complex.reCLM hf (turn_ne c hu) ht s)
      (cap_bound c Complex.imCLM hf (turn_ne c hu) ht s)) hv
  rw [div_lt_iff₀ (c.length_pos ht)] at z
  dsimp only [y,axis] at z
  rwa [period,mean,div_mul_cancel₀ _ (c.length_pos ht).ne'] at z

/-- Uniform law relative to the fixed origin, stated on material
labels. The center used in the rescaling is independent of t. -/
theorem radial_limit (hf : c.IsNormalFEF) (hu : Minimal c) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ u,
      abs (|K c| * ‖c.position t u‖/c.length t - 1) < ε := by
  intro ε he
  filter_upwards [fixed_limit c hf hu ε he,eventually_ge_atTop 0] with t hv ht u
  let p := c.regularPositionAt ht
  let s := p.arclength u
  have y : (profile c ht).curve s = c.position t u := by
    change p.position (p.arclengthInverse (p.arclength u)) = p.position u
    rw [p.arclength_inverse_right]
  have b := hv ht s
  rw [y] at b
  have q := abs_norm_sub_norm_le ((K c:ℂ)*c.position t u)
    (-((c.length t:ℂ)*(profile c ht).normal s))
  rw [sub_neg_eq_add,norm_neg,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (c.length_pos ht),
    (profile c ht).normal_unit,mul_one] at q
  have h := q.trans_lt b
  rw [div_sub_one (c.length_pos ht).ne',abs_div,abs_of_pos (c.length_pos ht),
    div_lt_iff₀ (c.length_pos ht)]
  exact h

end Center

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Center
open Dynamics
variable (c : ForwardImmersion)

/-- The position law uses actual labels and no moving translation.
The dimensional coefficient 2 is independent of the winding. -/
theorem fourth_power (hf : c.IsNormalFEF) (hu : Minimal c) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ u, |‖c.position t u‖^4/t-2| < ε := by
  intro ε he
  have hn := turn_ne c hu
  have a := (limit_of_product c hf hu).div_const (K c^4)
  rw [mul_div_cancel_right₀ _ (by positivity : K c^4 ≠ 0)] at a
  let f := fun z : ℝ × ℝ => z.1^4 * z.2
  have h : ContinuousAt f (1,2) := by dsimp [f]; fun_prop
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp h ε he
  filter_upwards [radial_limit c hf hu δ hδ,Metric.tendsto_nhds.mp a δ hδ,
    eventually_gt_atTop 0] with t hr hl ht u
  let y := (|K c| * ‖c.position t u‖/c.length t, c.length t^4/t/K c^4)
  have d : dist y ((1,2) : ℝ × ℝ) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hr u) hl
  have v : f y = ‖c.position t u‖^4/t := by
    have hp := c.length_pos ht.le
    dsimp only [f,y]
    rw [div_pow,mul_pow,Even.pow_abs (by decide : Even 4)]
    field_simp
  have w := q d
  rwa [Real.dist_eq,v,show f (1,2) = 2 by simp [f]] at w

end Center

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Center.axis_spread
#print axioms LengthGrowth.Threshold.Center.k_normal
#print axioms LengthGrowth.Threshold.Center.mark_bound
#print axioms LengthGrowth.Threshold.Center.cap_bound
#print axioms LengthGrowth.Threshold.Center.cap_limit
#print axioms LengthGrowth.Threshold.Center.fixed_limit
#print axioms LengthGrowth.Threshold.Center.radial_limit
#print axioms LengthGrowth.Threshold.Center.fourth_power
