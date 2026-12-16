import Migration.Focus.Trigonometry
import Migration.Focus.Inverse

/-! An elementary scalar estimate with a strict constant for the energy. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

/-- Integral over a moving interval of length π, divided by two. -/
def window (f : ℝ → ℝ) (x : ℝ) := (∫ t in x..x+π, f t)/2

theorem window_d {g : ℝ → ℝ} (a : Continuous g) (p : Function.Antiperiodic g π) (x : ℝ) :
    HasDerivAt (window g) (-g x) x := by
  have e : window g = fun y => (primitive g (y+π)-primitive g y)/2 := by
    funext y
    unfold window primitive
    rw [←intervalIntegral.integral_add_adjacent_intervals (a.intervalIntegrable 0 y)
      (a.intervalIntegrable y (y+π))]
    ring
  rw [e]
  apply ((((prim_d a (x+π)).comp x ((hasDerivAt_id' x).add_const π)).sub
      (prim_d a x)).div_const 2).congr_deriv
  rw [p];ring

theorem window_p {g : ℝ → ℝ} (p : Function.Antiperiodic g π) :
    Function.Antiperiodic (window g) π := by
  intro x
  unfold window
  rw [←intervalIntegral.integral_comp_add_right (a:=x) (b:=x+π)]
  simp only [p _,intervalIntegral.integral_neg,neg_div]

def sWin (f : ℝ → ℝ) := window (fun t => sin t*f t)
def cWin (f : ℝ → ℝ) := window (fun t => cos t*f t)
def slope (f : ℝ → ℝ) (x : ℝ) := -sin x*sWin f x-cos x*cWin f x

variable {f : ℝ → ℝ} (a : Continuous f) (p : Function.Periodic f π)
include p
theorem anti_sWin : Function.Antiperiodic (fun t => sin t*f t) π := by
  intro x; simp [sin_add_pi,p x]
theorem anti_cWin : Function.Antiperiodic (fun t => cos t*f t) π := by
  intro x; simp [cos_add_pi,p x]
theorem per_slope : Function.Periodic (slope f) π := by
  intro t
  have s : Function.Antiperiodic (sWin f) π := window_p (anti_sWin p)
  have c : Function.Antiperiodic (cWin f) π := window_p (anti_cWin p)
  simp [slope,sin_add_pi,cos_add_pi,s t,c t]
theorem per_roll : Function.Periodic (roll f) π := by
  intro x
  have k (t : ℝ) : f (x+π+t) = f (x+t) := by rw [add_right_comm,p]
  unfold roll
  simp only [k]

include a
theorem expression : roll f=fun x => cos x*sWin f x-sin x*cWin f x := by
  funext x
  rw [roll_half a p x]
  have q : (fun t => π/2*sin t*f (x+t)) =
      (fun t => π/2*(sin ((x+t)-x)*f (x+t))) := by
    funext t; rw [add_sub_cancel_left];ring
  unfold half sWin cWin window
  rw [q,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun t => sin (t-x)*f t) x,add_zero]
  have e : (fun t => sin (t-x)*f t) =
      (fun t => cos x*(sin t*f t)-sin x*(cos t*f t)) := by
    funext t; rw [sin_sub];ring
  have c : Continuous (fun t => cos x*(sin t*f t)) := by fun_prop
  have d : Continuous (fun t => sin x*(cos t*f t)) := by fun_prop
  rw [e,intervalIntegral.integral_sub (c.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have m := pi_pos.ne'
  field_simp

theorem dRoll (x : ℝ) : HasDerivAt (roll f) (slope f x) x := by
  rw [expression a p]
  have h : HasDerivAt (sWin f) (-(sin x*f x)) x :=
    window_d (continuous_sin.mul a) (anti_sWin p) x
  have k : HasDerivAt (cWin f) (-(cos x*f x)) x :=
    window_d (continuous_cos.mul a) (anti_cWin p) x
  apply (((hasDerivAt_cos x).mul h).sub ((hasDerivAt_sin x).mul k)).congr_deriv
  unfold slope; ring

theorem dSlope (x : ℝ) : HasDerivAt (slope f) (f x-roll f x) x := by
  rw [expression a p]
  have h : HasDerivAt (sWin f) (-(sin x*f x)) x :=
    window_d (continuous_sin.mul a) (anti_sWin p) x
  have k : HasDerivAt (cWin f) (-(cos x*f x)) x :=
    window_d (continuous_cos.mul a) (anti_cWin p) x
  apply ((((hasDerivAt_sin x).neg).mul h).sub ((hasDerivAt_cos x).mul k)).congr_deriv
  simp only [Pi.neg_apply]
  linear_combination f x * sin_sq_add_cos_sq x

end

section

open Real

def linearWeight (t : ℝ) := t-π/2
def centeredWeight (t : ℝ) := π/2*sin t - 1
def oddWeight (t : ℝ) := (π/2-t)*sin t

theorem linear_norm : half (fun t => linearWeight t^2) ≤ 5/6 := by
  have d (t : ℝ) : HasDerivAt (fun z => (z-π/2)^3/3) (linearWeight t^2) t := by
    apply ((((hasDerivAt_id' t).sub_const (π/2)).pow 3).div_const 3).congr_deriv
    unfold linearWeight; ring
  have c : Continuous (fun t => linearWeight t^2) := by unfold linearWeight; fun_prop
  unfold half
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable 0 π), div_le_iff₀ pi_pos]
  linarith [mul_lt_mul_of_pos_left pi_small pi_pos,pi_pos]

theorem centered_norm : half (fun t => centeredWeight t^2) ≤ 1/4 := by
  let F := fun t => π^2/8*(t-sin t*cos t)+π*cos t+t
  have d (t : ℝ) : HasDerivAt F (centeredWeight t^2) t := by
    have u := hasDerivAt_id' t
    have a := hasDerivAt_sin t
    have b := hasDerivAt_cos t
    apply (((((u.sub (a.mul b)).const_mul (π^2/8)).add (b.const_mul π)).add u)).congr_deriv
    unfold centeredWeight
    linear_combination -(π^2/8)*sin_sq_add_cos_sq t
  have c : Continuous (fun t => centeredWeight t^2) := by unfold centeredWeight; fun_prop
  unfold half
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable 0 π),div_le_iff₀ pi_pos]
  simp only [F,sin_pi,sin_zero,cos_pi,cos_zero]
  linarith [mul_lt_mul_of_pos_left pi_small pi_pos]

theorem odd_norm : half (fun t => oddWeight t^2) ≤ 1/4 := by
  let F := fun t => (t-π/2)^3/6 - (t-π/2)^2*sin (2*t)/4 -
      (t-π/2)*cos (2*t)/4+sin (2*t)/8
  have d (t : ℝ) : HasDerivAt F (oddWeight t^2) t := by
    have u := (hasDerivAt_id' t).sub_const (π/2)
    have a := ((hasDerivAt_id' t).const_mul 2).sin
    have b := ((hasDerivAt_id' t).const_mul 2).cos
    apply (((((u.pow 3).div_const 6).sub (((u.pow 2).mul a).div_const 4)).sub
      ((u.mul b).div_const 4)).add (a.div_const 8)).congr_deriv
    simp only [oddWeight,cos_two_mul',Pi.pow_apply]
    linear_combination -((t-π/2)^2/2)*sin_sq_add_cos_sq t
  have c : Continuous (fun t => oddWeight t^2) := by unfold oddWeight; fun_prop
  unfold half
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable 0 π),div_le_iff₀ pi_pos]
  simp only [F,sin_two_pi,cos_two_pi,mul_zero,sin_zero,cos_zero]
  linarith [mul_lt_mul_of_pos_left pi_small pi_pos,pi_pos]

end

section

open Real

theorem mass_const (k : ℝ) : mass (fun _ => k)=k^2 := mean_const _
theorem prod_const (k : ℝ) (f : ℝ → ℝ) :
    prod (fun _ => k) f=k*mean f := mean_scale k
theorem mass_centered {f : ℝ → ℝ} (c : Continuous f) :
    mass (fun x => f x-mean f) = mass f-(mean f)^2 := by
  rw [mass_sub c (g:=fun _ => mean f) continuous_const,mass_const,prod_comm,prod_const]
  ring

theorem half_by_parts {w f : ℝ → ℝ} (p : Function.Periodic w π)
    (d : ∀ t, HasDerivAt w (f t) t) (c : Continuous f) (x : ℝ) :
    half (fun t => linearWeight t*f (x+t))=w x-mean w := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have h (t : ℝ) : HasDerivAt (fun z => (z-π/2)*w (x+z))
      (w (x+t)+(t-π/2)*f (x+t)) t := by
    apply (((hasDerivAt_id' t).sub_const (π/2)).mul
      ((d (x+t)).comp t ((hasDerivAt_id' t).const_add x))).congr_deriv
    simp
  have cf : Continuous (fun t => (t-π/2)*f (x+t)) := by fun_prop
  have ca : Continuous (fun t => w (x+t)) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=π)
    (fun t _ => h t) ((ca.add cf).intervalIntegrable 0 π)
  rw [intervalIntegral.integral_add (ca.intervalIntegrable 0 π) (cf.intervalIntegrable 0 π),
    p x,add_zero] at e
  rw [←half_shift cw p x]
  unfold half linearWeight
  rw [div_eq_iff pi_pos.ne',sub_mul,div_mul_cancel₀ _ pi_pos.ne']
  linarith

theorem variance {w f : ℝ → ℝ} (p : Function.Periodic w π)
    (d : ∀ t, HasDerivAt w (f t) t) (c : Continuous f) (q : Function.Periodic f π) :
    mass w-5/6*mass f ≤ mean w^2 := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have h : mass (fun x => w x-mean w) ≤ 5/6*mass f := by
    apply mass_dom (cw.sub continuous_const)
    intro x _
    have cp : Continuous (fun t => f (x+t)) := by fun_prop
    have cl : Continuous linearWeight := by unfold linearWeight; fun_prop
    have a := half_cs cl cp
    have pf : Function.Periodic (fun t => f t^2) π := fun t => by simp [q t]
    rw [half_by_parts p d c x,half_shift (f:=fun t => f t^2) (c.pow 2) pf] at a
    exact a.trans (mul_le_mul_of_nonneg_right linear_norm (mass_nn f))
  rw [mass_centered cw] at h
  linarith

theorem mean_deriv_zero {u v : ℝ → ℝ} (p : Function.Periodic u T)
    (d : ∀ t, HasDerivAt u (v t) t) (c : Continuous v) : mean v=0 := by
  have a := p 0
  rw [zero_add] at a
  rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable _ _),a,sub_self,zero_div]

theorem roll_control {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    prod f (roll f)+mass (slope f)/6 ≤ mean f^2 := by
  have cr := cont_roll c
  have cs : Continuous (slope f) :=
    continuous_iff_continuousAt.mpr fun _ => (dSlope c p _).continuousAt
  have q : Function.Periodic (fun x => roll f x*slope f x) π :=
    fun x => by simp [per_roll p x,per_slope p x]
  have d (x : ℝ) : HasDerivAt (fun t => roll f t*slope f t)
      ((slope f x^2+f x*roll f x)-roll f x^2) x := by
    apply ((dRoll c p x).mul (dSlope c p x)).congr_deriv
    ring
  have v := mean_deriv_zero (half_period q) d
    (((cs.pow 2).add (c.mul cr)).sub (cr.pow 2))
  rw [mean_sub (g:=fun t => slope f t^2+f t*roll f t) (h:=fun t => roll f t^2)
    ((cs.pow 2).add (c.mul cr)) (cr.pow 2),
    mean_add (g:=fun t => slope f t^2) (h:=fun t => f t*roll f t) (cs.pow 2) (c.mul cr)] at v
  have r := variance (per_roll p) (dRoll c p) cs (per_slope p)
  rw [mean_roll c (half_period p)] at r
  change mass (slope f)+prod f (roll f)-mass (roll f)=0 at v
  linarith

theorem roll_upper {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    prod f (roll f) ≤ mean f^2 := by
  linarith [roll_control c p,mass_nn (slope f)]

theorem roll_cost {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π)
    (z : mean f=0) : mass (slope f) ≤ 6*(-prod f (roll f)) := by
  have a := roll_control c p
  rw [z] at a
  linarith

end

section

open Real

theorem small_prod {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    (h : mass g ≤ mass f/4) :
    -mass f/2 ≤ prod f g ∧ prod f g ≤ mass f/2 := by
  have p : prod f g^2 ≤ mass f*(mass f/4) :=
    (cs a b).trans (mul_le_mul_of_nonneg_left h (mass_nn f))
  constructor <;> nlinarith [mass_nn f]

theorem anti_bound {f : ℝ → ℝ} (c : Continuous f) (p : Function.Antiperiodic f π) :
    -mass f/2 ≤ prod f (roll f) ∧ prod f (roll f) ≤ mass f/2 := by
  apply small_prod c (cont_roll c)
  apply mass_dom (cont_roll c)
  intro x _
  rw [roll_anti c p]
  have pf : Function.Periodic (fun t => f t^2) π := fun t => by simp [p t]
  have cp : Continuous (fun t => f (x+t)) := by fun_prop
  have cl : Continuous oddWeight := by unfold oddWeight; fun_prop
  have a := half_cs cl cp
  rw [half_shift (f:=fun t => f t^2) (c.pow 2) pf] at a
  exact a.trans ((mul_le_mul_of_nonneg_right odd_norm (mass_nn f)).trans_eq (by ring))

theorem small_center {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    mass (fun x => roll f x-mean f) ≤ mass f/4 := by
  apply mass_dom ((cont_roll c).sub continuous_const)
  intro x _
  have pf : Function.Periodic (fun t => f t^2) π := fun t => by simp [p t]
  have cp : Continuous (fun t => f (x+t)) := by fun_prop
  have cl : Continuous centeredWeight := by unfold centeredWeight; fun_prop
  have a := half_cs cl cp
  have e : half (fun t => centeredWeight t*f (x+t))=roll f x-mean f := by
    simp only [centeredWeight,sub_mul,one_mul]
    have d : Continuous (fun t => π/2*sin t*f (x+t)) := by fun_prop
    rw [half_sub d cp,half_shift c p,roll_half c p]
  rw [e,half_shift (f:=fun t => f t^2) (c.pow 2) pf] at a
  exact a.trans ((mul_le_mul_of_nonneg_right centered_norm (mass_nn f)).trans_eq (by ring))

theorem periodic_bound {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    -mass f/2 ≤ prod f (roll f) ∧ prod f (roll f) ≤ mean f^2 := by
  refine ⟨?_,roll_upper c p⟩
  have h := (small_prod (g:=fun x => roll f x-mean f) c ((cont_roll c).sub continuous_const) (small_center c p)).1
  · rw [prod_comm,prod_sub (cont_roll c) (g:=fun _ => mean f) continuous_const c,prod_const,
      prod_comm] at h
    nlinarith [sq_nonneg (mean f)]

end

section

open Real

/-- If f has periodic primitive L/k, its negative quadratic form is
controlled by the size of L/k instead of the size of f. -/
theorem primitive_test {f L : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π)
    (z : mean f=0) (P : Function.Periodic L T) {k : ℝ} (d : ∀ x, HasDerivAt L (k*f x) x) :
    -6*mass L ≤ k^2*prod f (roll f) := by
  have l : Continuous L := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have s : Continuous (slope f) :=
    continuous_iff_continuousAt.mpr fun _ => (dSlope c p _).continuousAt
  have q : Function.Periodic (fun x => L x*roll f x) T :=
    fun x => by simp only [P x,half_period (per_roll p) x]
  have h (x : ℝ) : HasDerivAt (fun t => L t*roll f t)
      (k*(f x*roll f x)+L x*slope f x) x := by
    apply ((d x).mul (dRoll c p x)).congr_deriv; ring
  have a : Continuous (fun t => k*(f t*roll f t)) :=
    continuous_const.mul (c.mul (cont_roll c))
  have b : Continuous (fun t => L t*slope f t) := l.mul s
  have r := mean_deriv_zero q h (a.add b)
  rw [mean_add a b,mean_scale] at r
  change k*prod f (roll f)+prod L (slope f)=0 at r
  have t := (cs l s).trans (mul_le_mul_of_nonneg_left (roll_cost c p z) (mass_nn L))
  rw [show prod L (slope f) = -(k*prod f (roll f)) by linarith] at t
  rcases lt_or_ge (prod f (roll f)) 0 with j|j
  · apply le_of_mul_le_mul_left _ (neg_pos.mpr j)
    linarith
  · exact le_trans (by linarith [mass_nn L]) (mul_nonneg (sq_nonneg _) j)

end

end MigrationGeometry.Focus
