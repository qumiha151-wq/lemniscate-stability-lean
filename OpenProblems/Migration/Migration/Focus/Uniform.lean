import Migration.Focus.Averages
import Migration.Focus.Inverse

/-! A positive majorant for the right inverse and its uniform bound. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
theorem weight_moment : mean (fun t => weight t*sin t^2)=2/3 := by
  let F := fun t => (π-t)*(cos t^3/3 - cos t) - 2*sin t/3 - sin t^3/9
  have d (t : ℝ) : HasDerivAt F (weight t*sin t^2) t := by
    have c := hasDerivAt_cos t
    have s := hasDerivAt_sin t
    apply (((((hasDerivAt_id' t).const_sub π).mul
      (((c.pow 3).div_const 3).sub c)).sub ((s.const_mul 2).div_const 3)).sub
      ((s.pow 3).div_const 9)).congr_deriv
    simp only [weight,Pi.sub_apply,Pi.pow_apply]
    linear_combination ((t-π)*sin t-cos t/3)*sin_sq_add_cos_sq t
  have c := contW.mul (continuous_sin.pow 2)
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable 0 T), div_eq_iff tpos.ne']
  simp [T,F,sin_two_pi,cos_two_pi]
  ring

namespace Oval
variable (E : Oval)

def R := max E.a E.b
def ratio := E.d/E.R^2
def gain := 1-2/3*E.ratio^2

theorem Rpos : 0 < E.R := E.ha.trans_le (le_max_left _ _)
theorem ratio_pos : 0 < E.ratio := div_pos E.positive (sq_pos_of_pos E.Rpos)
theorem ratio_le : E.ratio ≤ 1 := by
  rw [ratio,div_le_iff₀ (sq_pos_of_pos E.Rpos),one_mul,sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) E.hb.le E.Rpos.le
theorem gain_pos : 0 < E.gain := by
  unfold gain; nlinarith [E.ratio_le,E.ratio_pos]
theorem gain_lt : E.gain<1 := by
  unfold gain; nlinarith [E.ratio_pos]

theorem leR (x : ℝ) : E.D x ≤ E.R := by
  have a : E.a ≤ E.R := le_max_left _ _
  have b : E.b ≤ E.R := le_max_right _ _
  have c : E.D x^2 ≤ E.R^2 := by
    rw [E.square,X,Y,mul_pow,mul_pow]
    calc
      _ ≤ E.R^2*cos x^2+E.R^2*sin x^2 := add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ E.ha.le a 2) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ E.hb.le b 2) (sq_nonneg _))
      _ = _ := by rw [←mul_add,cos_sq_add_sin_sq,mul_one]
  nlinarith [E.Rpos]

theorem ratio_dot (x t : ℝ) :
    E.dot x (x+t)^2 ≤ 1-E.ratio^2*sin t^2 := by
  let w := E.X₀ x*E.Y₀ (x+t)-E.Y₀ x*E.X₀ (x+t)
  have a : E.D x*E.D (x+t)*w=E.d*sin t := by simpa only [add_sub_cancel_left] using E.area₂ x (x+t)
  have b : E.D x*E.D (x+t) ≤ E.R^2 := by
    rw [sq]; exact mul_le_mul (E.leR x) (E.leR _) (E.pos _).le E.Rpos.le
  have c : E.ratio^2*sin t^2 ≤ w^2 := by
    unfold ratio
    rw [←mul_pow,div_mul_eq_mul_div,←a,div_pow,
        div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos E.Rpos)),mul_pow,mul_comm (w^2)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_pos (E.pos _) (E.pos _)).le b 2) (sq_nonneg _)
  have m : E.dot x (x+t)^2+w^2=1 := E.dot_sq x (x+t)
  linarith

theorem cdot (x : ℝ) : Continuous (fun t => E.dot x (x+t)) := by
  have a := E.contX
  have b := E.contY
  unfold dot
  fun_prop
theorem dot_energy (x : ℝ) :
    mean (fun t => weight t*E.dot x (x+t)^2) ≤ E.gain := by
  have p : Continuous (fun t => weight t*E.dot x (x+t)^2) := contW.mul ((E.cdot x).pow 2)
  have q : Continuous (fun t => E.ratio^2 * (weight t*sin t^2)) :=
    continuous_const.mul (contW.mul (continuous_sin.pow 2))
  apply le_trans (mean_le p (contW.sub q) ?_)
  · change mean (fun t => weight t-E.ratio^2*(weight t*sin t^2)) ≤ E.gain
    rw [mean_sub contW q, mean_scale, mean_weight, weight_moment,gain]
    exact le_of_eq (by ring)
  intro t ht
  dsimp
  linarith [mul_le_mul_of_nonneg_left (E.ratio_dot x t) (weight_nonneg ht)]
end Oval

end

section

open Real
namespace Oval
variable (E : Oval) {f : ℝ → ℝ}

theorem cont_inv (c : Continuous f) : Continuous (E.inv f) := by
  have x := E.contX
  have y := E.contY
  have z := contW
  apply mean_cont (g:=fun x t => weight t*E.dot x (x+t)*f (x+t))
  unfold Function.uncurry dot
  fun_prop

theorem pointwise (c : Continuous f) (x : ℝ) :
    E.inv f x^2 ≤ E.gain*roll (fun t => f t^2) x := by
  let b := E.inv f x
  let g := E.gain
  let w := fun t => weight t*E.dot x (x+t)*f (x+t)
  let p := fun t => weight t*E.dot x (x+t)^2
  let q := fun t => weight t*f (x+t)^2
  have a : Continuous (fun t => f (x+t)) := by fun_prop
  have cw : Continuous w := (contW.mul (E.cdot x)).mul a
  have cp : Continuous p := contW.mul ((E.cdot x).pow 2)
  have cq : Continuous q := contW.mul (a.pow 2)
  have cb : Continuous (fun t => b^2*p t) := continuous_const.mul cp
  have cg : Continuous (fun t => g^2*q t) := continuous_const.mul cq
  have cl : Continuous (fun t => (2*b*g)*w t) := continuous_const.mul cw
  have cr : Continuous (fun t => b^2*p t+g^2*q t) := cb.add cg
  have k := mean_le cl cr (fun t ht => by
    dsimp only [w,p,q]
    linarith [mul_nonneg (weight_nonneg ht) (sq_nonneg (b*E.dot x (x+t)-g*f (x+t)))])
  rw [mean_add cb cg,mean_scale,mean_scale,mean_scale] at k
  have d : mean p ≤ g := E.dot_energy x
  have w₀ : mean w=b := rfl
  rw [w₀] at k
  change b^2 ≤ g*mean q
  apply le_of_mul_le_mul_left _ (show 0<g from E.gain_pos)
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg b)]

theorem uniform (c : Continuous f) {K : ℝ} (m : ∀ t, |f t|≤K) (x : ℝ) :
    E.inv f x^2 ≤ E.gain*K^2 := by
  have a : Continuous (fun t => weight t*f (x+t)^2) :=
    contW.mul ((c.comp (continuous_const.add continuous_id)).pow 2)
  have b : Continuous (fun t => K^2*weight t) := continuous_const.mul contW
  have p := mean_le a b (fun t ht => by
    have e := pow_le_pow_left₀ (abs_nonneg _) (m (x+t)) 2
    rw [sq_abs] at e
    rw [mul_comm (K^2)]
    exact mul_le_mul_of_nonneg_left e (weight_nonneg ht))
  rw [mean_scale,mean_weight,mul_one] at p
  exact (E.pointwise c x).trans (mul_le_mul_of_nonneg_left p E.gain_pos.le)

theorem energy (c : Continuous f) (p : Function.Periodic f T) :
    mean (fun x => E.inv f x^2) ≤ E.gain*mean (fun x => f x^2) := by
  have a : Continuous (fun x => E.inv f x^2) := (E.cont_inv c).pow 2
  have b : Continuous (fun x => f x^2) := c.pow 2
  have m : Continuous (fun x => E.gain*roll (fun x => f x^2) x) :=
    continuous_const.mul (cont_roll b)
  have k := mean_le a m (fun x _ => E.pointwise c x)
  have q : Function.Periodic (fun x => f x^2) T := fun t => by simp [p t]
  rw [mean_scale,mean_roll b q] at k
  exact k

theorem bounded_solution (c : Continuous f) (p : Function.Periodic f T)
    (m : E.Compatible f) :
    ∃ h y, E.Solution h y f ∧
      mean (fun x => h x^2) ≤ E.gain*mean (fun x => f x^2) ∧
      ∀ K, (∀ x, |f x| ≤ K) → ∀ x, h x^2 ≤ E.gain*K^2 := by
  obtain ⟨y,s⟩ := E.inverse c p m
  exact ⟨_,y,s,E.energy c p,fun _ u => E.uniform c u⟩
end Oval

end

end MigrationGeometry.Focus
