import Migration.Density.Chord
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

/-! A whole-line argument based on a real differential inequality. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace SignFlux
variable {f g : ℝ → ℝ} {C : ℝ}

theorem cannot_grow (hp : 0<C) (d : ∀ x, HasDerivAt f (g x) x)
    (bound : ∀ x, f x ^ 2 ≤ C*g x) (a : ℝ) : f a ≤ 0 := by
  by_contra! h
  have m : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv]
    exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) (bound x)) hp
  let b := a+C/f a
  have hab : a<b := lt_add_of_pos_right _ (div_pos hp h)
  have k (x : ℝ) (hx : a≤x) : 0<f x := lt_of_lt_of_le h (m hx)
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (f⁻¹) (fun t => -g t/f t^2) hab
    (fun t ht => ((d t).inv (k t ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht => (d t).inv (k t ht.1.le).ne')
  have d0 : b-a=C/f a := by unfold b; ring
  have ox := k x hx.1.le
  have ob := k b hab.le
  simp only [Pi.inv_apply, d0] at e
  field_simp at e
  nlinarith [mul_le_mul_of_nonneg_right (bound x) ob.le,
    mul_pos (sq_pos_of_pos ox) h]

/-- A global real Riccati differential inequality on the entire line forces
the zero function. No bound on the first derivative is assumed. -/
theorem entire (hp : 0<C) (d : ∀ x, HasDerivAt f (g x) x)
    (bound : ∀ x, f x ^ 2 ≤ C*g x) : ∀ x, f x = 0 := by
  have ds (y : ℝ) : HasDerivAt (fun t => -f (-t)) (g (-y)) y := by
    convert ((d (-y)).comp y (hasDerivAt_id' y).neg).neg using 1 <;> try rfl
    simp
  intro x
  have n := cannot_grow hp ds (fun t => by simpa using bound (-t)) (-x)
  simp only [neg_neg,neg_nonpos] at n
  exact le_antisymm (cannot_grow hp d bound x) n
end SignFlux

end

section

namespace SignFlux

theorem weighted {a h v w p q D C x : ℝ} (ha : 1≤a)
    (hh : 0≤h) (hv : 0≤v) (hw : 0<w) (hc : 0<C)
    (hd : D=a^2+x^2) (e : |p|≤a*w*h*v)
    (b : w*(v^2+h^2)≤q) (m : w*h^2 ≤ C*(1+x^2)) :
    (p/D)^2 ≤ (2*a^2*C)*((q*D-p*(2*x))/D^2) := by
  have pa : 0<a := lt_of_lt_of_le one_pos ha
  have pd : 0<D := by rw [hd];positivity
  have b1 : 2*|x| * a ≤ D := by rw [hd]; nlinarith [sq_nonneg (|x|-a),sq_abs x]
  have b2 : w*h^2 ≤ C*D := by
    apply m.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [hd]; nlinarith
  have cross : 2*x*p ≤ D*w*h*v := calc
    2*x*p ≤ |2*x*p| := le_abs_self _
    _ = 2*|x| * |p| := by rw [abs_mul, abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ 2*|x| * (a*w*h*v) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = 2*|x| * a*(w*h*v) := by ring
    _ ≤ D*(w*h*v) := mul_le_mul_of_nonneg_right b1 (by positivity)
    _ = _ := by ring
  have s : D*w*v^2 ≤ 2*(q*D-p*(2*x)) := by
    linarith [mul_le_mul_of_nonneg_left b pd.le,
      mul_nonneg (mul_pos pd hw).le (sq_nonneg (v-h)),
      mul_nonneg (mul_pos pd hw).le (sq_nonneg h)]
  have t : p^2 ≤ (2*a^2*C)*(q*D-p*(2*x)) := calc
    p^2 = |p|^2 := (sq_abs p).symm
    _ ≤ (a*w*h*v)^2 := pow_le_pow_left₀ (abs_nonneg _) e 2
    _ = a^2*w*v^2*(w*h^2) := by ring
    _ ≤ a^2*w*v^2*(C*D) := mul_le_mul_of_nonneg_left b2 (by positivity)
    _ = a^2*C*(D*w*v^2) := by ring
    _ ≤ a^2*C*(2*(q*D-p*(2*x))) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by ring
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right t (sq_nonneg _)
end SignFlux

end

section

/-- A scalar complex equation on the whole line in divergence form.
Only derivatives of the function and its weighted flux are needed. -/
structure LineEquation where
  σ : ℂ
  w : ℝ → ℝ
  V : ℝ → ℝ
  h : ℝ → ℂ
  v : ℝ → ℂ
  pos : ∀ x, 0<w x
  first : ∀ x, HasDerivAt h (v x) x
  second : ∀ x, HasDerivAt (fun u => (w u:ℂ) * v u)
    (- (w x:ℂ) * (σ + V x) * h x) x

namespace LineEquation
variable (o : LineEquation)

def current (x : ℝ) := conj (o.h x)*((o.w x:ℂ)*o.v x)

theorem current_d (x : ℝ) :
    HasDerivAt o.current ((o.w x:ℂ)*((‖o.v x‖:ℂ)^2 -
      (o.σ + o.V x)*(‖o.h x‖:ℂ)^2)) x := by
  have a : HasDerivAt (fun a => conj (o.h a)) (conj (o.v x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (o.first x)
  convert a.mul (o.second x) using 1 <;> try rfl
  rw [←Complex.conj_mul',←Complex.conj_mul']
  ring

def P (L x : ℝ) := (o.current x).re-L*(o.current x).im

def slope (L x : ℝ) := o.w x*(‖o.v x‖^2+(L*o.σ.im-o.σ.re-o.V x)*‖o.h x‖^2)

theorem dp (L x : ℝ) : HasDerivAt (o.P L) (o.slope L x) x := by
  have d := o.current_d x
  have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d
  have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d
  convert r.sub (i.const_mul L) using 1 <;> try rfl
  simp [slope,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
  ring

theorem size (L x : ℝ) : |o.P L x| ≤ (1+|L|)*o.w x*‖o.h x‖*‖o.v x‖ := by
  unfold P
  have e := abs_sub (o.current x).re (L*(o.current x).im)
  rw [abs_mul] at e
  refine e.trans ((add_le_add (Complex.abs_re_le_norm _)
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg L))).trans ?_)
  rw [current, norm_mul, RCLike.norm_conj, norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (o.pos x)]
  exact le_of_eq (by ring)
end LineEquation

end

section

namespace LineEquation
variable (o : LineEquation)

/-- A bound only on the potential from above suffices. Neither a lower
bound on the weight nor any growth assumption on the flux occurs. -/
theorem liouville (freq : o.σ.im ≠ 0)
    {C H : ℝ} (hc : 0<C) (potential : ∀ x, o.V x ≤ H)
    (growth : ∀ x, o.w x*‖o.h x‖^2 ≤ C*(1+x^2)) :
    ∀ x, o.h x = 0 ∧ o.v x = 0 := by
  let L := (1+H+o.σ.re)/o.σ.im
  let a := 1+|L|
  let d (x : ℝ) := a^2+x^2
  have ha : 1≤a := le_add_of_nonneg_right (abs_nonneg L)
  have pa : 0<a := lt_of_lt_of_le one_pos ha
  have pd (x : ℝ) : 0<d x := by unfold d; positivity
  have ge (x : ℝ) : o.w x*(‖o.v x‖^2+‖o.h x‖^2) ≤ o.slope L x := by
    have hL : L * o.σ.im = 1+H+o.σ.re := div_mul_cancel₀ _ freq
    unfold slope
    apply mul_le_mul_of_nonneg_left _ (o.pos x).le
    apply add_le_add_right
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [potential x])
  let F (x : ℝ) := o.P L x/d x
  let G (x : ℝ) := (o.slope L x*d x-o.P L x*(2*x))/d x^2
  have df (x : ℝ) : HasDerivAt F (G x) x := by
    have a0 : HasDerivAt d (2*x) x := by
      simpa [d] using ((hasDerivAt_id' x).pow 2).const_add (a^2)
    exact (o.dp L x).div a0 (pd x).ne'
  have z := SignFlux.entire (show 0<2*a^2*C by positivity) df
    (fun x => SignFlux.weighted ha (norm_nonneg _) (norm_nonneg _) (o.pos x)
      hc (show d x=a^2+x^2 from rfl) (o.size L x) (ge x) (growth x))
  have pp : o.P L = (fun _ => 0) := funext fun x =>
    (div_eq_zero_iff.mp (z x)).resolve_right (pd x).ne'
  intro x
  have zero : o.slope L x = 0 := by
    have d1 := o.dp L x
    rw [pp] at d1
    exact d1.unique (hasDerivAt_const _ _)
  have le : ‖o.v x‖^2 + ‖o.h x‖^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right ((ge x).trans zero.le) (o.pos x)
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖o.v x‖,sq_nonneg ‖o.h x‖]

end LineEquation

end

section

namespace Scalar
variable {M m F : ℝ → ℝ} {h v a : ℝ → ℂ} {σ : ℂ}

theorem divide_flux (x : ℝ) (hp : 0<M x) (dM : HasDerivAt M (m x) x)
    (dv : HasDerivAt v (a x) x)
    (eq : (M x:ℂ)*(a x+σ*h x) = (m x:ℂ)*v x-(F x:ℂ)*h x) :
    HasDerivAt (fun t => ((1/M t:ℝ):ℂ)*v t)
      (-((1/M x:ℝ):ℂ)*(σ+(F x/M x:ℝ))*h x) x := by
  have nz : (M x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  convert dv.div dM.ofReal_comp nz using 1 <;> try rfl
  · funext t
    rw [Pi.div_apply]
    push_cast
    ring
  · push_cast
    field_simp
    linear_combination -eq

/-- A variable mass. The differentiated quantity may have only linear
growth. There is no a priori restriction on its derivative. -/
theorem zero (freq : σ.im ≠ 0) {E H C : ℝ} (he : 0<E) (hc : 0<C)
    (pos : ∀ x, E≤M x) (potential : ∀ x, F x/M x ≤ H)
    (dM : ∀ x, HasDerivAt M (m x) x)
    (d1 : ∀ x, HasDerivAt h (v x) x) (d2 : ∀ x, HasDerivAt v (a x) x)
    (eq : ∀ x, (M x:ℂ)*(a x+σ*h x) = (m x:ℂ)*v x-(F x:ℂ)*h x)
    (size : ∀ x, ‖h x‖^2 ≤ C*(1+x^2)) :
    ∀ x, h x = 0 ∧ v x = 0 := by
  have hp (x : ℝ) := lt_of_lt_of_le he (pos x)
  let o : LineEquation := ⟨σ, fun x => 1/M x, fun x => F x/M x, h, v,
    fun x => one_div_pos.mpr (hp x), d1,
    fun x => divide_flux x (hp x) (dM x) (d2 x) (eq x)⟩
  apply o.liouville freq (show 0<1/E*C by positivity) potential
  intro x
  rw [mul_assoc]
  exact mul_le_mul (one_div_le_one_div_of_le he (pos x)) (size x)
    (sq_nonneg _) (by positivity)
end Scalar

end

end MigrationGeometry.Density
