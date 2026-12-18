import LengthGrowth.Threshold.Density

/-! # Velocity residual and uniform convergence of normalized curvature jets -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

namespace Shape

theorem mean_point {L : ℝ} {x : ℝ → ℝ} (hl : 0 < L) (hx : Continuous x) :
    ∃ a, x a = (∫ s in (0:ℝ)..L, x s) / L := by
  let Y := fun u => ∫ s in (0:ℝ)..u, x s
  have d (u : ℝ) : HasDerivAt Y (x u) u :=
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 u)
      hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  obtain ⟨a,_,ha⟩ := exists_hasDerivAt_eq_slope Y x hl
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => d s)
  exact ⟨a,by simpa only [Y,intervalIntegral.integral_same,sub_zero] using ha⟩

theorem mean_oscillation {L : ℝ} {x y : ℝ → ℝ} (hl : 0 < L) (hx : Function.Periodic x L)
    (hy : Function.Periodic y L) (d : ∀ s, HasDerivAt x (y s) s) (hc : Continuous y)
    (u : ℝ) :
    2 * |x u - (∫ s in (0:ℝ)..L, x s)/L| ≤ ∫ s in (0:ℝ)..L, |y s| := by
  obtain ⟨a,ha⟩ := mean_point hl (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt)
  obtain ⟨v,hv,e⟩ := hx.exists_mem_Ico hl u a
  let g := fun z => x (a+z)
  let f := fun z => y (a+z)
  have dg (s : ℝ) : HasDerivAt g (f s) s := (d (a+s)).comp_of_eq s
    ((hasDerivAt_id' s).const_add a) rfl |>.congr_deriv (by simp [f])
  have loop : g L = g 0 := by simpa [g] using hx a
  have h := closed_path (X:=g) (Y:=f) (hc.comp (continuous_const.add continuous_id')) dg
    loop (show v-a ∈ Icc 0 L from ⟨sub_nonneg.mpr hv.1,by linarith only [hv.2]⟩)
  have h1 : Function.Periodic (fun s => |y s|) L := fun s => by simp [hy s]
  have i := h1.intervalIntegral_add_eq a 0
  rw [zero_add] at i
  simp only [g,f,Real.norm_eq_abs,add_sub_cancel,add_zero] at h
  rw [intervalIntegral.integral_comp_add_left (fun z => |y z|),add_zero,i] at h
  rwa [e,←ha]

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

namespace Shape

/-- The constant and linear Taylor terms cancel under integration.
This estimate has no smallness or sign condition. -/
theorem force_square {x m v M : ℝ} (h : |x| ≤ M) (j : |m| ≤ M) :
    v^2 + (v+x^3/2-m^3/2)^2 ≤
      3*((v+x^3/2)^2-m^6/4) - 3*m^3*v -
        (9/2)*m^5*(x-m) + 9*M^4*(x-m)^2 := by
  have hp : 0 ≤ M := (abs_nonneg _).trans j
  have a : |x^2+x*m+m^2| ≤ 3*M^2 := by
    have u : |x^2| ≤ M^2 := by rw [abs_pow];gcongr
    have w : |m^2| ≤ M^2 := by rw [abs_pow];gcongr
    have q : |x*m| ≤ M^2 := by rw [abs_mul,sq];gcongr
    linarith only [u,w,q,abs_add_le (x^2+x*m) (m^2),abs_add_le (x^2) (x*m)]
  have b : |m^3*(x+2*m)| ≤ M^3*(3*M) := by
    rw [abs_mul,abs_pow]
    have q : |x+2*m| ≤ 3*M := by
      have u := abs_add_le x (2*m)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
      linarith only [h,j,u]
    gcongr
  have r : (x^2+x*m+m^2)^2 - 3*m^3*(x+2*m) ≤ 18*M^4 := by
    have p : |x^2+x*m+m^2|^2 ≤ (3*M^2)^2 := by gcongr
    rw [sq_abs] at p
    linarith only [p,(abs_le.mp b).1]
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (x-m)),
    sq_nonneg (v+x^3-m^3)]

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

namespace Shape
variable (p : ClosedFrenetCurve)

def second := ∫ s in (0:ℝ)..p.period, p.curvature₂ s ^ 2
def velocity (m : ℝ) := ∫ s in (0:ℝ)..p.period, (p.force s-m^3/2)^2

theorem second_nonneg : 0 ≤ second p :=
  intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun _ => sq_nonneg _)

theorem velocity_nonneg (m : ℝ) : 0 ≤ velocity p m :=
  intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun _ => sq_nonneg _)

theorem second_mean :
    (∫ s in (0:ℝ)..p.period, p.curvature₂ s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => p.curvature₁_deriv s)
    (p.curvature₂_continuous.intervalIntegrable 0 p.period),sub_eq_zero]
  simpa using p.curvature₁_periodic 0

theorem recover {m M : ℝ}
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period)
    (hk : ∀ s, |p.curvature s| ≤ M) (hm : |m| ≤ M) :
    second p + velocity p m ≤ 3*(p.dissipation - p.period*m^6/4) +
      9*M^4*(∫ s in (0:ℝ)..p.period, (p.curvature s-m)^2) := by
  let g := fun s => 3*(p.force s^2 - m^6/4) - 3*m^3*p.curvature₂ s -
    (9/2)*m^5*(p.curvature s-m) + 9*M^4*(p.curvature s-m)^2
  have cf := p.force_continuous
  have ck := p.curvature_continuous
  have cy := p.curvature₂_continuous
  have cg : Continuous g := by unfold g; fun_prop
  have i (s : ℝ) : p.curvature₂ s^2 + (p.force s-m^3/2)^2 ≤ g s :=
    force_square (hk s) hm
  calc
    _ = ∫ s in (0:ℝ)..p.period, p.curvature₂ s^2 + (p.force s-m^3/2)^2 := by
      unfold second velocity
      rw [intervalIntegral.integral_add] <;> apply Continuous.intervalIntegrable <;> fun_prop
    _ ≤ ∫ s in (0:ℝ)..p.period, g s := by
      exact intervalIntegral.integral_mono_on p.period_pos.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) (cg.intervalIntegrable _ _)
        (fun s _ => i s)
    _ = _ := by
      unfold g ClosedFrenetCurve.dissipation
      simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
        [intervalIntegral.integral_add,intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
        second_mean p,h,sub_zero,smul_eq_mul]
      ring

/-- Scale invariant error estimate. -/
theorem scaled_recover {m M : ℝ}
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period)
    (hk : ∀ s, |p.period * p.curvature s| ≤ M) (hm : |p.period*m| ≤ M) :
    p.period^5*(second p + velocity p m) ≤
      3*(p.period^5*p.dissipation - (m*p.period)^6/4) +
      9*M^4*(p.period * ∫ s in (0:ℝ)..p.period, (p.curvature s-m)^2) := by
  have hl := p.period_pos
  have aux (x : ℝ) (hx : |p.period*x| ≤ M) : |x| ≤ M/p.period := by
    rw [abs_mul,abs_of_pos hl,mul_comm] at hx
    exact (le_div_iff₀ hl).mpr hx
  apply (mul_le_mul_of_nonneg_left
    (recover p h (fun x => aux _ (hk x)) (aux _ hm)) (pow_nonneg hl.le 5)).trans
  apply le_of_eq
  field_simp

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

namespace Shape
variable (p : ClosedFrenetCurve)

theorem gradient (s : ℝ) :
    2 * |p.period^2 * p.curvature₁ s| ≤ Real.sqrt (p.period^5 * second p) := by
  have y : Function.Periodic p.curvature₂ p.period := by
    intro t
    have h := (p.curvature₁_deriv (t+p.period)).comp_of_eq t
      ((hasDerivAt_id' t).add_const p.period) rfl
    have hh : p.curvature₁ ∘ (fun z => z + p.period) = p.curvature₁ :=
      funext (fun z => p.curvature₁_periodic z)
    rw [hh,mul_one] at h
    exact h.unique (p.curvature₁_deriv t)
  have h0 : (∫ x in (0:ℝ)..p.period, p.curvature₁ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.curvature_deriv x)
      (p.curvature₁_continuous.intervalIntegrable 0 p.period),sub_eq_zero]
    simpa using p.curvature_periodic 0
  have h := mean_oscillation p.period_pos p.curvature₁_periodic y p.curvature₁_deriv
    p.curvature₂_continuous s
  rw [h0,zero_div,sub_zero] at h
  have cs : (∫ x in (0:ℝ)..p.period, |p.curvature₂ x|)^2 ≤ p.period*second p := by
    simpa [second] using interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ)))
      p.curvature₂_continuous.abs p.period_pos.le
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul,abs_of_nonneg (sq_nonneg p.period)]
  have v := sq_le_sq' (by linarith only [h,abs_nonneg (p.curvature₁ s)] :
    -(∫ x in (0:ℝ)..p.period, |p.curvature₂ x|) ≤ 2 * |p.curvature₁ s|) h
  linarith only [mul_le_mul_of_nonneg_left (v.trans cs) (show 0 ≤ p.period^4 by positivity)]

theorem curvature {m : ℝ}
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period) (s : ℝ) :
    4 * |p.period * p.curvature s - m*p.period| ≤ Real.sqrt (p.period^5 * second p) := by
  have hp := p.period_pos
  have k := mean_oscillation hp p.curvature_periodic p.curvature₁_periodic p.curvature_deriv
    p.curvature₁_continuous s
  rw [h,mul_div_cancel_right₀ _ hp.ne'] at k
  let H := Real.sqrt (p.period^5 * second p)
  have pt (x : ℝ) : |p.curvature₁ x| ≤ H / (2*p.period^2) := by
    have h1 := gradient p x
    rw [abs_mul,abs_of_nonneg (sq_nonneg p.period)] at h1
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp only [H]
    linarith only [h1]
  have v := intervalIntegral.integral_mono_on hp.le
    (p.curvature₁_continuous.abs.intervalIntegrable (μ:=volume) _ _)
    (intervalIntegrable_const (c:=H/(2*p.period^2))) (fun x _ => pt x)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v
  have w := k.trans v
  rw [show p.period*p.curvature s - m*p.period = p.period*(p.curvature s-m) by ring,
    abs_mul,abs_of_pos hp]
  change _ ≤ H
  field_simp at w
  linarith only [w]

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)
open Shape

theorem bounded_peak (hf : c.IsNormalFEF) (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    ∃ M : ℝ, |K c| ≤ M ∧ ∀ᶠ t in atTop, ∀ ht : 0 ≤ t, ∀ s,
      |(profile c ht).period * (profile c ht).curvature s| ≤ M := by
  let a := 8388608 * (K c)^2 * (K c^6/4)
  have h := ((hu.const_mul 8388608).mul (dissipation_limit c hf hu)).eventually_le_const
    (show a < a+1 by linarith)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a+1+|K c|,by linarith only [ha],?_⟩
  filter_upwards [h] with t hw ht s
  let p := profile c ht
  have e : p.energy = c.energy t := (c.regularPositionAt ht).closedFrenetCurve_energy
  have d : p.dissipation = c.dissipation t := (c.regularPositionAt ht).closedFrenetCurve_dissipation
  have q := p.energy_dissipation_controls_curvature s
  rw [e,d] at q
  have l : p.period = c.length t := period c ht
  have hs : |p.period * p.curvature s|^6 ≤ a+1 := by
    apply le_trans _ hw
    rw [abs_mul,abs_of_pos p.period_pos,l,mul_pow,U_id]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ c.length t^6 by positivity)]
  have hb : |p.period*p.curvature s| ≤ a+1 := by
    rcases le_total |p.period*p.curvature s| 1 with h1|h1
    · linarith only [h1,ha]
    exact (le_self_pow₀ h1 (by norm_num : (6:ℕ) ≠ 0)).trans hs
  exact hb.trans (le_add_of_nonneg_right (abs_nonneg _))

def error (t : ℝ) := if ht : 0 ≤ t then
    (c.length t)^5 * (second (profile c ht) + velocity (profile c ht) (mean c t))
  else 0

theorem error_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ error c t := by
  rw [error,dif_pos ht]
  exact mul_nonneg (pow_nonneg (c.length_pos ht).le _) (add_nonneg (second_nonneg _)
    (velocity_nonneg _ _))

theorem error_control (hf : c.IsNormalFEF) {t M : ℝ} (ht : 0 ≤ t) (hm : |K c| ≤ M)
    (h : ∀ s, |(profile c ht).period * (profile c ht).curvature s| ≤ M) :
    error c t ≤ 3*(c.length t^5*c.dissipation t-K c^6/4)+9*M^4*deficit c t := by
  have ht' : mean c t * (profile c ht).period = K c := by
    rw [period,mean,div_mul_cancel₀ _ (c.length_pos ht).ne']
  have j := scaled_recover _ (turn c hf ht) h (by rw [mul_comm,ht'];exact hm)
  have d : (profile c ht).dissipation = c.dissipation t :=
    (c.regularPositionAt ht).closedFrenetCurve_dissipation
  rw [spread_at c hf ht,ht',period,d] at j
  rwa [error,dif_pos ht]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

theorem error_limit (hf : c.IsNormalFEF) (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    Tendsto (error c) atTop (𝓝 0) := by
  obtain ⟨M,hm,h⟩ := bounded_peak c hf hu
  have a := (((dissipation_limit c hf hu).sub_const (K c ^6/4)).const_mul 3).add
    ((hu.sub_const (K c^2)).const_mul (9*M^4))
  rw [sub_self,sub_self,mul_zero,mul_zero,add_zero] at a
  refine tendsto_const_nhds.squeeze' a ?_ ?_
  · exact (eventually_ge_atTop 0).mono (fun _ ht => error_nonneg c ht)
  · filter_upwards [h,eventually_ge_atTop 0] with t he ht
    exact error_control c hf ht hm (he ht)

theorem controls {t : ℝ} (ht : 0 ≤ t) (hf : c.IsNormalFEF) (u : ℝ) :
    4 * |c.length t * curvature (c.position t) u - K c| ≤ Real.sqrt (error c t) ∧
    2 * |c.length t ^ 2 * curvatureGradient (c.position t) u| ≤ Real.sqrt (error c t) := by
  let p := c.regularPositionAt ht
  let s := p.arclength u
  have k : (profile c ht).curvature s = curvature (c.position t) u := by
    rw [profile, PeriodicRegularPosition.closedFrenetCurve_curvature,show s = _ from
      (rfl : s = (c.regularPositionAt ht).arclength u),PeriodicRegularPosition.arclength_inverse_right]
    rfl
  have v : (profile c ht).curvature₁ s = curvatureGradient (c.position t) u := by
    rw [profile, PeriodicRegularPosition.arclength_curvature_slope,show s = _ from
      (rfl : s = (c.regularPositionAt ht).arclength u),PeriodicRegularPosition.arclength_inverse_right]
    rfl
  have a := Shape.curvature _ (turn c hf ht) s
  have b := Shape.gradient (profile c ht) s
  rw [period,k,mean,div_mul_cancel₀ _ (c.length_pos ht).ne'] at a
  rw [period,v] at b
  have h : Real.sqrt (c.length t^5 * Shape.second (profile c ht)) ≤ Real.sqrt (error c t) := by
    rw [error,dif_pos ht]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Shape.velocity_nonneg _ _)) (pow_nonneg (c.length_pos ht).le _))
  exact ⟨a.trans h,b.trans h⟩

def Uniform (ε t : ℝ) : Prop := ∀ u,
    |c.length t * curvature (c.position t) u - K c| < ε ∧
    |c.length t ^ 2 * curvatureGradient (c.position t) u| < ε

theorem uniform_limit (hf : c.IsNormalFEF) (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    ∀ ε > 0, ∀ᶠ t in atTop, Uniform c ε t := by
  intro ε he
  have h := (error_limit c hf hu).sqrt
  rw [Real.sqrt_zero] at h
  filter_upwards [h.eventually_lt_const he,eventually_ge_atTop 0] with t hv ht u
  obtain ⟨a,b⟩ := controls c ht hf u
  constructor
  · linarith only [a,hv,he]
  · linarith only [b,hv,he]

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Shape.mean_oscillation
#print axioms LengthGrowth.Threshold.Shape.force_square
#print axioms LengthGrowth.Threshold.Shape.scaled_recover
#print axioms LengthGrowth.Threshold.Shape.curvature
#print axioms LengthGrowth.Threshold.Shape.gradient
#print axioms LengthGrowth.Threshold.Dynamics.error_control
#print axioms LengthGrowth.Threshold.Dynamics.bounded_peak
#print axioms LengthGrowth.Threshold.Dynamics.error_limit
#print axioms LengthGrowth.Threshold.Dynamics.uniform_limit
