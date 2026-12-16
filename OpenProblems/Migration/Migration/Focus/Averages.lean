import Migration.Focus.Geometry
import Mathlib.Analysis.Real.Pi.Bounds

/-! Periodic averaging, positivity and quadratic identities. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

abbrev T := 2*π
theorem tpos : 0 < T := mul_pos two_pos pi_pos
def mean (f : ℝ → ℝ) := (∫ t in (0:ℝ)..T, f t)/T
def weight (t : ℝ) := (π-t)*sin t

theorem weight_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ weight t := by
  unfold weight
  rcases le_total t π with p|p
  · exact mul_nonneg (sub_nonneg.mpr p) (sin_nonneg_of_nonneg_of_le_pi ht.1 p)
  have h : 0 ≤ sin (t-π) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr p) (by unfold T at ht;linarith [ht.2])
  rw [sin_sub_pi] at h
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p) (by linarith)

theorem contW : Continuous weight :=
  (continuous_const.sub continuous_id).mul continuous_sin
theorem intW : (∫ t in (0:ℝ)..T, weight t) = T := by
  have d (t : ℝ) : HasDerivAt (fun r => (r-π)*cos r - sin r) (weight t) t := by
    apply ((((hasDerivAt_id' t).sub_const π).mul (hasDerivAt_cos t)).sub
      (hasDerivAt_sin t)).congr_deriv
    unfold weight; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (contW.intervalIntegrable 0 T)]
  simp [T,cos_two_pi,sin_two_pi]

theorem mean_shift (f : ℝ → ℝ) (p : Function.Periodic f T) (x : ℝ) :
    (∫ t in (0:ℝ)..T, f (x+t))=T*mean f := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,p.intervalIntegral_add_eq x 0,
    zero_add,mean,mul_div_cancel₀ _ tpos.ne']

theorem centered {w f : ℝ → ℝ} (p : Function.Periodic w T)
    (d : ∀ t, HasDerivAt w (f t) t) (c : Continuous f) (x : ℝ) :
    (∫ t in (0:ℝ)..T, (t-π)*f (x+t))=T*(w x-mean w) := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have h (t : ℝ) : HasDerivAt (fun z => (z-π)*w (x+z))
      (w (x+t)+(t-π)*f (x+t)) t := by
    apply (((hasDerivAt_id' t).sub_const π).mul
      ((d (x+t)).comp t ((hasDerivAt_id' t).const_add x))).congr_deriv
    simp
  have cf : Continuous (fun t => (t-π)*f (x+t)) := by fun_prop
  have ca : Continuous (fun t => w (x+t)) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=T)
    (fun t _ => h t) ((ca.add cf).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (ca.intervalIntegrable 0 T) (cf.intervalIntegrable 0 T),
    p x,add_zero,mean_shift w p] at e
  unfold T at e ⊢
  linarith

theorem mean_scale {g : ℝ → ℝ} (k : ℝ) : mean (fun t => k*g t) = k*mean g := by
  unfold mean
  rw [intervalIntegral.integral_const_mul]
  ring
theorem mean_const (k : ℝ) : mean (fun _ => k) = k := by
  unfold mean
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm,mul_div_cancel_right₀ _ tpos.ne']

theorem mean_weight : mean weight=1 := by
  rw [mean,intW,div_self tpos.ne']
theorem mean_sub {g h : ℝ → ℝ} (c : Continuous g) (d : Continuous h) :
    mean (fun x => g x-h x)=mean g-mean h := by
  unfold mean
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (d.intervalIntegrable _ _)]
  ring
theorem mean_add {g h : ℝ → ℝ} (c : Continuous g) (d : Continuous h) :
    mean (fun x => g x+h x)=mean g+mean h := by
  unfold mean
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (d.intervalIntegrable _ _)]
  ring
theorem mean_le {g h : ℝ → ℝ} (c : Continuous g) (d : Continuous h)
    (p : ∀ t ∈ Icc (0:ℝ) T, g t ≤ h t) : mean g ≤ mean h :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on tpos.le
    (c.intervalIntegrable _ _) (d.intervalIntegrable _ _) p) tpos.le

end

section

open Real
theorem mean_swap {g : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry g)) :
    mean (fun x => mean (g x))=mean (fun t => mean (fun x => g x t)) := by
  have h : Integrable (Function.uncurry g)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
    rw [Measure.prod_restrict]
    exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have m := integral_integral_swap h
  simp only [mean, integral_div,
    intervalIntegral.integral_of_le tpos.le, ← integral_Icc_eq_integral_Ioc]
  rw [m]

theorem mean_cont {g : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry g)) :
    Continuous (fun x => mean (g x)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c
    continuous_const).div_const _

def roll (f : ℝ → ℝ) (x : ℝ) := mean (fun t => weight t*f (x+t))
theorem cont_roll {f : ℝ → ℝ} (c : Continuous f) : Continuous (roll f) := by
  apply mean_cont (g:=fun x t => weight t*f (x+t))
  exact (contW.comp continuous_snd).mul (c.comp (continuous_fst.add continuous_snd))

theorem mean_roll {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T) :
    mean (roll f) = mean f := by
  have k : Continuous (Function.uncurry (fun x t => weight t*f (x+t))) :=
    (contW.comp continuous_snd).mul (c.comp (continuous_fst.add continuous_snd))
  have z (t : ℝ) : mean (fun x => weight t*f (x+t)) = mean f*weight t := by
    rw [mean_scale,show (fun x => f (x+t))=(fun x => f (t+x)) by
        funext x; rw [add_comm x t]]
    unfold mean
    rw [mean_shift f p,mul_div_cancel_left₀ _ tpos.ne']
    rw [mul_comm]
    rfl
  unfold roll
  rw [mean_swap k]
  simp only [z]
  rw [mean_scale,mean_weight,mul_one]

theorem mean_sq_pos {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T)
    {x : ℝ} (nx : f x ≠ 0) : 0 < mean (fun t => f t^2) := by
  have a : Continuous (fun t => f (x+t)^2) := by fun_prop
  have k := intervalIntegral.integral_pos tpos a.continuousOn
    (fun t _ => sq_nonneg _) ⟨0,left_mem_Icc.mpr tpos.le,
      by rw [add_zero]; exact sq_pos_of_ne_zero nx⟩
  have q : Function.Periodic (fun t => f t^2) T := fun t => by simp [p t]
  rw [mean_shift _ q x] at k
  exact pos_of_mul_pos_right k tpos.le

end

section

open Real

theorem pi_small : π^2<10 := by nlinarith [pi_lt_d2,pi_pos]
theorem anti_period {f : ℝ → ℝ} (p : Function.Antiperiodic f π) : Function.Periodic f T := by
  intro x
  rw [show T=π+π by unfold T;ring,←add_assoc,p,p,neg_neg]
theorem half_period {f : ℝ → ℝ} (p : Function.Periodic f π) : Function.Periodic f T := by
  intro x
  rw [show T=π+π by unfold T;ring,←add_assoc,p,p]
theorem anti_mean {f : ℝ → ℝ} (p : Function.Antiperiodic f π) : mean f=0 := by
  have a := mean_shift f (anti_period p) π
  have e : (fun x => f (π+x))=(fun x => -f x) := by
    funext x; rw [add_comm,p]
  rw [e,intervalIntegral.integral_neg,mean,mul_div_cancel₀ _ tpos.ne'] at a
  unfold mean
  rw [show (∫ x in (0:ℝ)..T, f x) = 0 by linarith,zero_div]

def prod (f g : ℝ → ℝ) := mean (fun x => f x*g x)
def mass (f : ℝ → ℝ) := mean (fun x => f x^2)

theorem prod_comm (f g : ℝ → ℝ) : prod f g=prod g f := by
  unfold prod; simp only [mul_comm]
theorem prod_self (f : ℝ → ℝ) : prod f f=mass f := by simp [prod,mass,sq]
theorem mass_nn (f : ℝ → ℝ) : 0≤mass f :=
  div_nonneg (intervalIntegral.integral_nonneg tpos.le (fun _ _ => sq_nonneg _)) tpos.le
theorem mass_scale (c : ℝ) (f : ℝ → ℝ) : mass (fun x => c*f x)=c^2*mass f := by
  unfold mass; simp only [mul_pow,mean_scale]
theorem mass_dom {f : ℝ → ℝ} (c : Continuous f) {k : ℝ} (b : ∀ x ∈ Icc (0:ℝ) T, f x^2 ≤ k) :
    mass f ≤ k := by
  rw [←mean_const k]; exact mean_le (c.pow 2) continuous_const b

theorem prod_scale (c : ℝ) (f g : ℝ → ℝ) :
    prod (fun x => c*f x) g=c*prod f g := by
  unfold prod; simp only [mul_assoc,mean_scale]
theorem prod_add {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    {k : ℝ → ℝ} (c : Continuous k) :
    prod (fun x => f x+g x) k=prod f k+prod g k := by
  unfold prod
  simp only [add_mul]
  exact mean_add (a.mul c) (b.mul c)
theorem prod_sub {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    {k : ℝ → ℝ} (c : Continuous k) :
    prod (fun x => f x-g x) k=prod f k-prod g k := by
  unfold prod
  simp only [sub_mul]
  exact mean_sub (a.mul c) (b.mul c)

theorem mass_add {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    mass (fun x => f x+g x)=mass f+mass g+2*prod f g := by
  rw [←prod_self,prod_add a b (k:=fun x => f x+g x) (a.add b),prod_comm f,prod_comm g,prod_add a b a,
    prod_add a b b,prod_comm g,prod_self,prod_self]
  ring

theorem mass_sub {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    mass (fun x => f x-g x)=mass f+mass g-2*prod f g := by
  rw [←prod_self,prod_sub a b (k:=fun x => f x-g x) (a.sub b),prod_comm f,prod_comm g,prod_sub a b a,
    prod_sub a b b,prod_comm g,prod_self,prod_self]
  ring

theorem cs {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    prod f g^2 ≤ mass f*mass g := by
  have c (t : ℝ) : 0 ≤ t^2*mass f+mass g-2*(t*prod f g) := by
    rw [←prod_scale,←mass_scale,←mass_sub (f:=fun x => t*f x) (continuous_const.mul a) b]
    exact mass_nn _
  rcases (mass_nn f).eq_or_lt with z|p
  · rw [←z,zero_mul]
    have e := c ((mass g+1)/(2*prod f g))
    by_cases q : prod f g = 0
    · simp [q]
    rw [←z,mul_zero,zero_add] at e
    field_simp at e
    linarith
  have w := c (prod f g/mass f)
  field_simp at w
  linarith

theorem prod_range {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    2*prod f g ≤ mass f+mass g := by
  have k := mass_nn (fun x => f x-g x)
  rw [mass_sub a b] at k
  linarith

end

end MigrationGeometry.Focus
