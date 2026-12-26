import LengthGrowth.LongChords.WindowBudget

/-! # A chord estimate from a localized curvature test -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def tangent (e : ℂ) (s : ℝ) := inner ℝ e (c.tangent s)
def normal (e : ℂ) (s : ℝ) := inner ℝ e (I*c.tangent s)
def chord (r a : ℝ) := c.curve (a+r)-c.curve a
def axis (r a : ℝ) := r⁻¹ • chord c r a

@[fun_prop] theorem cT (e : ℂ) : Continuous (tangent c e) :=
  continuous_const.inner (continuous_iff_continuousAt.mpr (fun s => (c.tangent_deriv s).continuousAt))

@[fun_prop] theorem cN (e : ℂ) : Continuous (normal c e) :=
  continuous_const.inner (continuous_const.mul
    (continuous_iff_continuousAt.mpr (fun s => (c.tangent_deriv s).continuousAt)))

@[fun_prop] theorem cX : Continuous c.curve :=
  continuous_iff_continuousAt.mpr (fun s => (c.curve_deriv s).continuousAt)

@[fun_prop] theorem cChord (r : ℝ) : Continuous (chord c r) := by
  have := cX c
  unfold chord
  fun_prop

theorem dN (e : ℂ) (r a s : ℝ) :
    HasDerivAt (fun y => normal c e (a+r*y))
      (-bend c r (a+r*s)*tangent c e (a+r*s)) s := by
  let b := a+r*s
  have d : HasDerivAt (fun y => I*c.tangent y) ((-c.curvature b) • c.tangent b) b := by
    apply ((c.tangent_deriv b).const_mul I).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_neg,mul_left_comm I,←mul_assoc I,Complex.I_mul_I]
    ring
  have i : HasDerivAt (normal c e) (-c.curvature b*tangent c e b) b := by
    simpa only [tangent,normal,inner_zero_left,add_zero,real_inner_smul_right] using!
      (hasDerivAt_const b e).inner ℝ d
  apply (i.comp s (((hasDerivAt_id' s).const_mul r).const_add a)).congr_deriv
  unfold bend b;ring

theorem dK (r a s : ℝ) :
    HasDerivAt (fun y => bend c r (a+r*y)) (slope c r (a+r*s)) s := by
  apply (((c.curvature_deriv (a+r*s)).comp s
    (((hasDerivAt_id' s).const_mul r).const_add a)).const_mul r).congr_deriv
  unfold slope;ring

theorem frame (h : ‖e‖≤1) (s : ℝ) : normal c e s^2 ≤ 2*(1-tangent c e s) := by
  have i : tangent c e s^2+normal c e s^2 = ‖e‖^2 := by
    change (c.tangent s*conj e).re^2+(I*c.tangent s*conj e).re^2=_
    have a : Complex.normSq e*Complex.normSq (c.tangent s) = ‖e‖^2 := by
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,c.tangent_unit,one_pow,mul_one]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.I_re,
      Complex.I_im,Complex.normSq_apply] at a ⊢
    linear_combination a
  linarith only [i,sq_nonneg (1-tangent c e s),pow_le_pow_left₀ (norm_nonneg _) h 2]

end Test

end

/-! ## The normalized chord is the average unit tangent -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


theorem axis_integral (h : 0<r) (a : ℝ) :
    (∫ s in (0:ℝ)..1, c.tangent (a+r*s)) = axis c r a := by
  have ct := continuous_iff_continuousAt.mpr (fun s => (c.tangent_deriv s).continuousAt)
  rw [intervalIntegral.integral_comp_mul_left (fun x => c.tangent (a+x)) h.ne',
    mul_zero,mul_one,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => c.curve_deriv s) (ct.intervalIntegrable _ _),add_zero]
  rfl

theorem axis_small (h : 0<r) (a : ℝ) : ‖axis c r a‖≤1 := by
  rw [←axis_integral c h]
  have j := intervalIntegral.norm_integral_le_integral_norm
    (f:=fun s => c.tangent (a+r*s)) (μ:=volume) (show (0:ℝ)≤1 by norm_num)
  simpa only [c.tangent_unit,intervalIntegral.integral_const,sub_zero,one_smul] using j

theorem chord_len (h : 0<r) (a : ℝ) :
    ‖chord c r a‖=r*‖axis c r a‖ := by
  rw [axis,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos h]
  field_simp

theorem axis_loss (h : 0<r) (a : ℝ) :
    (∫ s in (0:ℝ)..1, (1-tangent c (axis c r a) (a+r*s))) ≤
      (2/r)*(r-‖chord c r a‖) := by
  have ct := continuous_iff_continuousAt.mpr (fun s => (c.tangent_deriv s).continuousAt)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,sub_zero,one_smul]
  let e := axis c r a
  have i : (∫ s in (0:ℝ)..1,tangent c e (a+r*s)) = ‖e‖^2 := by
    have g : Continuous (fun s => c.tangent (a+r*s)) := by fun_prop
    change (∫ s in (0:ℝ)..1, innerSL ℝ e (c.tangent (a+r*s))) = _
    rw [(innerSL ℝ e).intervalIntegral_comp_comm (g.intervalIntegrable _ _),
      axis_integral c h,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  rw [i,chord_len c h]
  change 1-‖e‖^2 ≤ 2/r*(r-r*‖e‖)
  field_simp
  nlinarith only [sq_nonneg (1-‖e‖)]

end Test

end

/-! ## Estimating one chord without differentiating its direction -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def gain (r W s : ℝ) := 24*W*scan r tent (fun y => bend c r y^2) s
def spent (r W s : ℝ) := scan r (fun _ => 1) (budget c r W) s

@[fun_prop] theorem cgain (r W : ℝ) : Continuous (gain c r W) := by unfold gain;fun_prop
@[fun_prop] theorem cspent (r W : ℝ) : Continuous (spent c r W) := by unfold spent;fun_prop

variable {c}
theorem Window.local_chord (p : Window c r W) (a : ℝ) :
    gain c r W a ≤ spent c r W a + (1200*W^2/r)*(r-‖chord c r a‖) := by
  let e := axis c r a
  let k (s) := bend c r (a+r*s)
  let v (s) := slope c r (a+r*s)
  let x (s) := tangent c e (a+r*s)
  let y (s) := normal c e (a+r*s)
  let F (s) := tent s*k s*y s
  let d (s) := ((1-2*s)*k s+tent s*v s)*y s-tent s*k s^2*x s
  have ck : Continuous k := by unfold k;fun_prop
  have cv : Continuous v := by unfold v;fun_prop
  have cx : Continuous x := by unfold x;fun_prop
  have cy : Continuous y := by unfold y;fun_prop
  have cd : Continuous d := by unfold d;fun_prop
  have j (s) : HasDerivAt F (d s) s := by
    have hk : HasDerivAt k (v s) s := dK c r a s
    have hy : HasDerivAt y (-k s*x s) s := dN c e r a s
    apply (((tent_deriv s).mul hk).mul hy).congr_deriv
    simp only [Pi.mul_apply,d];ring
  have z : (∫ s in (0:ℝ)..1,d s)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => j s) (cd.intervalIntegrable _ _)]
    simp [F,tent]
  have b (s : ℝ) (h : s∈Icc (0:ℝ) 1) :
      24*W*(tent s*k s^2+d s) ≤ budget c r W (a+r*s) + (600*W^2)*(1-x s) := by
    apply pointwise (a:=1-2*s) p.big (p.cap _) _ _ _ (frame c (axis_small c p.pos a) _) rfl
    · exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
    · unfold tent; nlinarith only [sq_nonneg (2*s-1)]
    · exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have i := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop) b
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable;fun_prop) (cd.intervalIntegrable _ _),z,add_zero,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at i
  apply i.trans
  apply add_le_add
  · simp only [spent,scan,one_mul,le_refl]
  · have h := mul_le_mul_of_nonneg_left (axis_loss c p.pos a) (show 0≤600*W^2 by positivity)
    exact h.trans_eq (by ring)

end Test

end

/-! ## The chord loss integrated over the entire physical period -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


def cost (r : ℝ) := (∫ s in 0..c.period, (r-‖chord c r s‖))/r^2

theorem cost_bound (h : 0<r) : cost c r ≤ c.period/r := by
  have i := intervalIntegral.integral_mono_on (μ:=volume) c.period_pos.le
    (by apply Continuous.intervalIntegrable;fun_prop) (intervalIntegrable_const (c:=r))
    (fun s _ => sub_le_self r (norm_nonneg (chord c r s)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at i
  unfold cost
  apply (div_le_iff₀ (by positivity)).mpr
  exact i.trans_eq (by field_simp)

theorem gain_period (r W : ℝ) : (∫ s in 0..c.period,gain c r W s) =
    8*W*r^2*c.energy := by
  have per : Function.Periodic (fun s => bend c r s^2) c.period := by
    intro s;simp only [bend_per c r s]
  unfold gain
  rw [intervalIntegral.integral_const_mul,scan_integral c r tent_cont (by fun_prop) per,
    tent_area,bending]
  ring

variable {c}
theorem Window.spent_period (p : Window c r W) :
    (∫ s in 0..c.period,spent c r W s) ≤ 5*W*r^2*c.energy := by
  unfold spent
  rw [scan_integral c r continuous_const (budget_cont c r W) (budget_per c r W),
    intervalIntegral.integral_const,sub_zero,one_smul,one_mul]
  simpa only [zero_add] using p.total 0

theorem Window.by_chord (p : Window c r W) (b : Test.cost c r ≤ B) :
    r*c.energy ≤ 400*B*W := by
  have h := p.pos
  have w : 0<W := by linarith only [p.big]
  have i := intervalIntegral.integral_mono_on (μ:=volume) c.period_pos.le
    ((cgain c r W).intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable;fun_prop) (fun s _ => p.local_chord s)
  rw [gain_period,intervalIntegral.integral_add ((cspent c r W).intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at i
  have j := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos h)).mp b)
    (show 0≤1200*W^2/r by positivity)
  have z := i.trans (add_le_add p.spent_period j)
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ h] at z
  apply le_of_mul_le_mul_left (a:=3*W*r^2) _ (by positivity)
  linarith only [z]

end Test

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Test.frame
#print axioms LengthGrowth.LongChords.Test.axis_loss
#print axioms LengthGrowth.LongChords.Test.Window.local_chord
#print axioms LengthGrowth.LongChords.Test.Window.by_chord
