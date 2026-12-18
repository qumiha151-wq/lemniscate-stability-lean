import LengthGrowth.IntervalL2
import LengthGrowth.StressIntegralEstimates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LengthGrowth.Threshold.Length

/-! # Comparison with the osculating frame of the mean curvature circle -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

namespace Shape
open Complex
variable (p : ClosedFrenetCurve)

/-- A closed path pays for the excursion in both directions. -/
theorem closed_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X Y : ℝ → E} {s L : ℝ} (hy : Continuous Y) (d : ∀ x, HasDerivAt X (Y x) x)
    (loop : X L = X 0) (hs : s ∈ Icc 0 L) :
    2 * ‖X s - X 0‖ ≤ ∫ x in (0:ℝ)..L, ‖Y x‖ := by
  have h (a b : ℝ) (hab : a ≤ b) : ‖X b - X a‖ ≤ ∫ x in a..b, ‖Y x‖ := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (hy.intervalIntegrable a b)]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have j := h s L hs.2
  rw [loop,norm_sub_rev] at j
  rw [← intervalIntegral.integral_add_adjacent_intervals (hy.norm.intervalIntegrable 0 s)
    (hy.norm.intervalIntegrable s L),two_mul]
  exact add_le_add (h 0 s hs.1) j

def rot (m s : ℝ) := Complex.exp (↑(m*s) * I)

theorem rot_deriv (m s : ℝ) : HasDerivAt (rot m) (rot m s * (↑m * I)) s := by
  convert! ((((hasDerivAt_id' s).const_mul m).ofReal_comp).mul_const I).cexp using 1
  simp [rot]

theorem rot_norm (m s : ℝ) : ‖rot m s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_zero (m : ℝ) : rot m 0 = 1 := by simp [rot]

theorem rot_inverse (m s : ℝ) : rot m s * rot (-m) s = 1 := by
  simp [rot,←Complex.exp_add]

theorem turn_period {m : ℝ} (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period) :
    rot m p.period = 1 := by
  let θ := fun x => ∫ z in (0:ℝ)..x, p.curvature z
  have dθ (s : ℝ) : HasDerivAt θ (p.curvature s) s :=
    intervalIntegral.integral_hasDerivAt_right (p.curvature_continuous.intervalIntegrable 0 s)
      p.curvature_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        p.curvature_continuous.continuousAt
  let H := fun s => Complex.exp (-((θ s:ℂ)*I))*p.tangent s
  have hd (s : ℝ) : HasDerivAt H 0 s := by
    convert! ((((dθ s).ofReal_comp.mul_const I).neg.cexp).mul (p.tangent_deriv s)) using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (intervalIntegrable_const (a:=0) (b:=p.period))
  have j : p.tangent p.period = p.tangent 0 := by simpa using p.tangent_periodic 0
  have k : p.tangent 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [p.tangent_unit]; norm_num)
  have a : θ 0 = 0 := by simp [θ]
  have b : θ p.period = m*p.period := h
  simp only [H,a,b,j,ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul,
    intervalIntegral.integral_zero,eq_comm (a := (0:ℂ)),sub_eq_zero] at eq
  have res := congrArg (fun y => rot m p.period * y) eq
  dsimp [rot] at res
  rw [← mul_assoc,← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at res
  exact (mul_right_cancel₀ k res).symm

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

namespace Shape
open Complex
variable (p : ClosedFrenetCurve)

def tilt (m s : ℝ) := rot (-m) s * p.tangent s
def refT (m s : ℝ) := rot m s * p.tangent 0
def reference (m s : ℝ) :=
  p.curve 0 + (rot m s - 1)*p.tangent 0/(↑m*I)

theorem tilt_deriv (m s : ℝ) :
    HasDerivAt (tilt p m) (↑(p.curvature s-m) * I * tilt p m s) s := by
  convert! (rot_deriv (-m) s).mul (p.tangent_deriv s) using 1
  simp only [ofReal_neg,ofReal_sub,tilt]
  ring

theorem rot_cont (m : ℝ) : Continuous (rot m) :=
  continuous_iff_continuousAt.mpr (fun x => (rot_deriv m x).continuousAt)

theorem tangent_est {m s : ℝ} (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period)
    (hs : s ∈ Icc 0 p.period) :
    2 * ‖p.tangent s - refT p m s‖ ≤
      Real.sqrt (p.period * ∫ x in (0:ℝ)..p.period, (p.curvature x - m)^2) := by
  have h0 : tilt p m 0 = p.tangent 0 := by simp [tilt,rot_zero]
  have hL : tilt p m p.period = tilt p m 0 := by
    have a := rot_inverse m p.period
    rw [turn_period p h,one_mul] at a
    have j : p.tangent p.period = p.tangent 0 := by simpa using p.tangent_periodic 0
    rw [h0,tilt,a,j,one_mul]
  have hc := p.curvature_continuous.sub (continuous_const (y:=m))
  have ht : Continuous (tilt p m) := (rot_cont _).mul p.tangent_continuous
  have e := closed_path (((Complex.continuous_ofReal.comp hc).mul (continuous_const (y:=I))).mul ht) (tilt_deriv p m) hL hs
  have exactNorm (x : ℝ) : ‖↑(p.curvature x-m)*I*tilt p m x‖ = |p.curvature x-m| := by
    simp only [tilt,norm_mul,norm_real,Real.norm_eq_abs,norm_I,rot_norm,p.tangent_unit,
      mul_one]
  change 2 * ‖tilt p m s - tilt p m 0‖ ≤ ∫ x in (0:ℝ)..p.period, ‖↑(p.curvature x-m)*I*tilt p m x‖ at e
  simp_rw [exactNorm] at e
  have aux : rot m s * (tilt p m s - tilt p m 0) = p.tangent s - refT p m s := by
    rw [h0,mul_sub,tilt,←mul_assoc,rot_inverse,one_mul,refT]
  rw [←aux,norm_mul,rot_norm,one_mul]
  refine e.trans (Real.le_sqrt_of_sq_le ?_)
  have cs := interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ))) hc.abs p.period_pos.le
  simpa [Real.norm_eq_abs] using cs

theorem reference_deriv {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    HasDerivAt (reference p m) (refT p m s) s := by
  convert! ((((rot_deriv m s).sub_const 1).mul_const (p.tangent 0)).div_const
    (↑m * I)).const_add (p.curve 0) using 1
  unfold refT
  have hi := I_ne_zero
  have hz : (m:ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  field_simp

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

namespace Shape
open Complex
variable (p : ClosedFrenetCurve)

theorem position_est {m s : ℝ} (hm : m ≠ 0)
    (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period)
    (hs : s ∈ Icc 0 p.period) :
    4 * ‖p.curve s - reference p m s‖ ≤
      p.period * Real.sqrt (p.period * ∫ x in (0:ℝ)..p.period, (p.curvature x - m)^2) := by
  have hc : Continuous (fun s => p.tangent s - refT p m s) :=
    p.tangent_continuous.sub ((rot_cont _).mul continuous_const)
  let g := fun x => p.curve x - reference p m x
  have d (x : ℝ) : HasDerivAt g (p.tangent x - refT p m x) x :=
    (p.curve_deriv x).sub (reference_deriv p hm x)
  have h0 : g 0 = 0 := by simp [g,reference,rot_zero]
  have hL : g p.period = g 0 := by
    have j : p.curve p.period = p.curve 0 := by simpa using p.curve_periodic 0
    simp [g,reference,rot_zero,turn_period p h,j]
  have e := closed_path hc d hL hs
  rw [h0, sub_zero] at e
  let y := Real.sqrt (p.period * ∫ x in (0:ℝ)..p.period, (p.curvature x-m)^2)
  have hb := intervalIntegral.integral_mono_on p.period_pos.le
    (hc.norm.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (c := y/2))
    (fun x hx => by linarith only [show 2*‖p.tangent x-refT p m x‖ ≤ y from tangent_est p h hx])
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  change 4*‖g s‖ ≤ p.period*y
  linarith only [e,hb]

theorem spread {m : ℝ} (h : (∫ x in (0:ℝ)..p.period, p.curvature x) = m*p.period) :
    p.period * (∫ x in (0:ℝ)..p.period, (p.curvature x-m)^2) =
    2 * p.energy * p.period - (m*p.period)^2 := by
  have e : (fun x => (p.curvature x-m)^2) =
      (fun x => p.curvature x^2 - 2*m*p.curvature x + m^2) := by funext x; ring
  have a := p.curvature_continuous
  have b : IntervalIntegrable (fun x => p.curvature x^2) volume 0 p.period := (a.pow 2).intervalIntegrable (μ:=volume) 0 p.period
  have c := (a.const_mul (2*m)).intervalIntegrable (μ:=volume) 0 p.period
  rw [e,intervalIntegral.integral_add (b.sub c) intervalIntegrable_const,
    intervalIntegral.integral_sub b c,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,h,ClosedFrenetCurve.energy]
  ring

end Shape

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

open Shape

abbrev profile {t : ℝ} (ht : 0 ≤ t) := (c.regularPositionAt ht).closedFrenetCurve
def mean (t : ℝ) := K c / c.length t

theorem period {t : ℝ} (ht : 0 ≤ t) : (profile c ht).period = c.length t :=
  (c.regularPositionAt ht).closedFrenetCurve_period

theorem turn (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..(profile c ht).period, (profile c ht).curvature x) =
      mean c t * (profile c ht).period := by
  rw [c.nash_closed_turn_at hf ht,mean,period,div_mul_cancel₀ _ (c.length_pos ht).ne']
  rfl

theorem spread_at (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    (profile c ht).period * (∫ x in (0:ℝ)..(profile c ht).period,
      ((profile c ht).curvature x - mean c t)^2) = deficit c t := by
  have e : (profile c ht).energy = c.energy t := (c.regularPositionAt ht).closedFrenetCurve_energy
  rw [Shape.spread _ (turn c hf ht),e,period,mean,div_mul_cancel₀ _ (c.length_pos ht).ne',
    deficit,U_id]

/-- Compare unit speed representatives, matching both data at the marked point. -/
def Round (ε t : ℝ) : Prop :=
  ∀ ht : 0 ≤ t, ∀ s ∈ Icc 0 (c.length t),
    ‖(profile c ht).tangent s - refT (profile c ht) (mean c t) s‖ < ε / 2 ∧
    ‖(profile c ht).curve s - reference (profile c ht) (mean c t) s‖ < ε * c.length t / 4

theorem quantitative (hf : c.IsNormalFEF) (hn : K c ≠ 0)
    {t ε : ℝ} (he : Real.sqrt (deficit c t) < ε) : Round c ε t := by
  intro ht s hs
  rw [← period c ht] at hs
  have a := tangent_est _ (turn c hf ht) hs
  have b := position_est (m:=mean c t) _ (div_ne_zero hn (c.length_pos ht).ne') (turn c hf ht) hs
  rw [spread_at c hf ht] at a b
  rw [period] at b
  constructor
  · linarith only [a,he]
  · linarith only [b,mul_lt_mul_of_pos_left he (c.length_pos ht)]

theorem shape_limit (hf : c.IsNormalFEF) (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    ∀ ε > 0, ∀ᶠ t in atTop, Round c ε t := by
  intro ε he
  have h : Tendsto (fun t => Real.sqrt (deficit c t)) atTop (𝓝 0) := by
    have v := (hu.sub_const (K c^2)).sqrt
    rw [sub_self,Real.sqrt_zero] at v
    exact v
  exact (h.eventually (gt_mem_nhds he)).mono fun _ ht => quantitative c hf (turn_ne c hu) ht

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Shape.closed_path
#print axioms LengthGrowth.Threshold.Shape.turn_period
#print axioms LengthGrowth.Threshold.Shape.tangent_est
#print axioms LengthGrowth.Threshold.Shape.reference_deriv
#print axioms LengthGrowth.Threshold.Shape.position_est
#print axioms LengthGrowth.Threshold.Shape.spread
#print axioms LengthGrowth.Threshold.Dynamics.spread_at
#print axioms LengthGrowth.Threshold.Dynamics.shape_limit
