import Migration.Focus.Oscillator
import Migration.Focus.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A bounded logarithmic primitive and a near optimal test on flat ellipses. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Oval
variable (E : Oval)

def logD (x : ℝ) := log (E.a/E.D x)
def skew := (E.a^2-E.b^2)/E.d
def cross (x : ℝ) := E.X₀ x*E.Y₀ x

theorem logD_d (x : ℝ) : HasDerivAt E.logD (E.skew*E.cross x) x := by
  have a := E.ha.ne'
  have b := E.hb.ne'
  have z := E.nz x
  apply ((((hasDerivAt_const x E.a).div (E.dD x) z).log (div_ne_zero a z))).congr_deriv
  simp only [Pi.div_apply]
  unfold skew d cross X₀ Y₀ D₁ X Y U V
  field_simp
  ring

theorem logD_cont : Continuous E.logD :=
  continuous_iff_continuousAt.mpr fun _ => (E.logD_d _).continuousAt
theorem logD_per : Function.Periodic E.logD T :=
  fun x => by simp only [logD,E.perD x]

theorem logD_nn (ab : E.b≤E.a) (x : ℝ) : 0≤E.logD x := by
  have h := E.leR x
  rw [R,max_eq_left ab] at h
  exact log_nonneg ((one_le_div (E.pos x)).mpr h)

theorem logD_sq (ab : E.b≤E.a) (x : ℝ) : cos x^2*E.logD x^2 ≤ 1/4 := by
  have a := E.ha
  have z := E.pos x
  have t : E.logD x ≤ E.a/E.D x/2 := by
    have h := log_le_sub_one_of_pos (show 0<E.a/E.D x/2 by positivity)
    rw [log_div (div_pos a z).ne' two_ne_zero] at h
    unfold logD
    linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (E.logD_nn ab x) t 2)
    (sq_nonneg (cos x))
  refine h.trans ?_
  have k := E.square x
  unfold X at k
  field_simp
  linarith [sq_nonneg (E.Y x)]

theorem logD_prod (x : ℝ) : sin x*cos x*(E.skew*E.cross x) ≤ sin x^2 := by
  have a := E.ha
  have b := E.hb
  have z := E.pos x
  unfold skew cross X₀ Y₀ X Y d
  have k := E.square x
  unfold X Y at k
  field_simp
  rw [k]
  nlinarith [sq_nonneg (E.b*sin x*cos x),sq_nonneg (E.b*sin x^2)]

theorem mean_sin_sq : mean (fun t => sin t^2)=1/2 := by
  have p : Function.Periodic (fun t => sin t*cos t) T :=
    fun x => by simp only [T,sin_add_two_pi,cos_add_two_pi]
  have d (x : ℝ) : HasDerivAt (fun t => sin t*cos t) (1-2*sin x^2) x := by
    apply ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).congr_deriv
    linarith [sin_sq_add_cos_sq x]
  have c : Continuous (fun t => 2*sin t^2) := by fun_prop
  have k := mean_deriv_zero p d (continuous_const.sub c)
  rw [mean_sub (g:=fun _ => 1) continuous_const c,mean_const,mean_scale] at k
  linarith

end Oval

end

section

open Real
namespace Oval
variable (E : Oval)

/-- A uniform estimate for the square of log(a/D), including arbitrarily
thin ovals.  Differentiate sin x cos x log(a/D)^2. -/
theorem logD_mass (ab : E.b ≤ E.a) : mass E.logD ≤ 3 := by
  let u := fun t => sin t*cos t*E.logD t^2
  let v := fun t => (2*cos t^2-1)*E.logD t^2+
    2*(sin t*cos t*(E.skew*E.cross t))*E.logD t
  let w := fun t => (1/2+2*sin t^2)-(1/2)*E.logD t^2
  have p : Function.Periodic u T :=
    fun t => by simp only [u,T,sin_add_two_pi,cos_add_two_pi,E.logD_per t]
  have d (x : ℝ) : HasDerivAt u (v x) x := by
    apply (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul ((E.logD_d x).pow 2)).congr_deriv
    simp only [v,Pi.pow_apply,Pi.mul_apply]
    linear_combination -(E.logD x)^2 * sin_sq_add_cos_sq x
  have l := E.logD_cont
  have a := E.contX
  have b := E.contY
  have cv : Continuous v := by unfold v cross; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have m := mean_deriv_zero p d cv
  have j : mean v ≤ mean w := by
    apply mean_le cv cw
    intro t _
    have k := mul_le_mul_of_nonneg_right (E.logD_prod t) (E.logD_nn ab t)
    have i : sin t^4 ≤ sin t^2 := by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (sin t*cos t)]
    unfold v w
    linarith [sq_nonneg (E.logD t-2*sin t^2),E.logD_sq ab t]
  have r : Continuous (fun t => 1/2+2*sin t^2) := by fun_prop
  have s : Continuous (fun t => 1/2*E.logD t^2) := by fun_prop
  have e : Continuous (fun t => 2*sin t^2) := by fun_prop
  unfold w at j
  rw [m,mean_sub r s,mean_add (g:=fun _ => 1/2) continuous_const e,
    mean_const,mean_scale,mean_scale,mean_sin_sq] at j
  unfold mass
  linarith

theorem cross_cont : Continuous E.cross := E.contX.mul E.contY
theorem cross_per : Function.Periodic E.cross π :=
  fun t => by simp [cross,E.antiX t,E.antiY t]
theorem cross_estimate (ab : E.b ≤ E.a) :
    -18 ≤ E.skew^2*prod E.cross (roll E.cross) := by
  have m : mean E.cross=0 := E.orth
  have h := primitive_test E.cross_cont E.cross_per m E.logD_per E.logD_d
  linarith [E.logD_mass ab]
end Oval

end

section

open Real

theorem roll_pos {f : ℝ → ℝ} (c : Continuous f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) (x : ℝ) :
    roll f x ∈ Icc (0:ℝ) 1 := by
  have e : Continuous (fun t => weight t*f (x+t)) :=
    contW.mul (c.comp (continuous_const.add continuous_id))
  constructor
  · rw [←mean_const 0]
    exact mean_le continuous_const e (fun t ht => mul_nonneg (weight_nonneg ht) (h _).1)
  rw [←mean_weight]
  exact mean_le e contW (fun t ht => mul_le_of_le_one_right (weight_nonneg ht) (h _).2)

theorem roll_lower {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) : 2*mean f-1 ≤ prod f (roll f) := by
  have e : Continuous (fun x => f x+roll f x) := c.add (cont_roll c)
  have b : Continuous (fun x => f x*roll f x) := c.mul (cont_roll c)
  have a : mean (fun x => f x+roll f x) ≤ mean (fun x => f x*roll f x+1) := by
    apply mean_le e (b.add continuous_const)
    intro t _
    simp only [Pi.add_apply]
    nlinarith [(h t).2,(roll_pos c h t).2]
  rw [mean_add c (cont_roll c),mean_add b (h:=fun _ => 1) continuous_const,mean_const,
    mean_roll c p] at a
  unfold prod;linarith

namespace Oval
variable (E : Oval)

theorem X_range (x : ℝ) : E.X₀ x^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by linarith [E.unit x,sq_nonneg (E.Y₀ x)]⟩
theorem Y_range (x : ℝ) : E.Y₀ x^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by linarith [E.unit x,sq_nonneg (E.X₀ x)]⟩

theorem trial :
    2*mass E.X₀-1+prod E.cross (roll E.cross) ≤ prod E.X₀ (E.inv E.X₀) := by
  rw [E.frame_inv E.contX,E.frame.split_prod E.contX E.contX]
  change _ ≤ prod (fun x => E.X₀ x*E.X₀ x) (roll (fun x => E.X₀ x*E.X₀ x))+
    prod (fun x => E.Y₀ x*E.X₀ x) (roll (fun x => E.Y₀ x*E.X₀ x))
  simp only [← sq,mul_comm (E.Y₀ _) (E.X₀ _)]
  exact add_le_add (roll_lower (f:=fun x => E.X₀ x^2) (E.contX.pow 2)
    (fun t => by simp [E.perX t]) E.X_range) le_rfl

theorem trial_sq (ab : E.b ≤ E.a) :
    E.skew^2*(2*mass E.X₀-1)-18 ≤ E.skew^2*prod E.X₀ (E.inv E.X₀) := by
  linarith [mul_le_mul_of_nonneg_left E.trial (sq_nonneg E.skew),E.cross_estimate ab]

theorem thin_trial (ab : E.b ≤ E.a/4) :
    (1-E.b/E.a-26*(E.b/E.a)^2)*mass E.X₀ ≤ prod E.X₀ (E.inv E.X₀) := by
  have a := E.ha
  have b := E.hb
  have k : 0 < E.skew := div_pos (by nlinarith) E.positive
  have d : 15/16*E.a^2 ≤ E.a^2-E.b^2 := by nlinarith
  have i : 4/5 ≤ mass E.X₀ := by
    rw [E.masses.1,le_div_iff₀ (add_pos a b)]
    linarith
  have j : 15/16 ≤ E.skew*(E.b/E.a) := by
    unfold skew Oval.d
    field_simp
    linarith
  have u : (1-E.b/E.a)*mass E.X₀=2*mass E.X₀-1 := by
    rw [E.masses.1]
    field_simp
    ring
  have v := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) j 2)
    i (by norm_num) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos k)
  rw [sub_mul,u]
  linarith [E.trial_sq (by linarith)]
end Oval

end

end MigrationGeometry.Focus
