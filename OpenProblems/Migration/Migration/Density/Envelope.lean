import Migration.Density.Comparison

/-! Pointwise estimates for periodic complex second-order equations. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Oscillator

variable (o : Oscillator)

theorem size (L x : ℝ) : |o.p L x| ≤ (1+|L|)*o.q x := by
  have a := size_proj L (conj (o.u x)*o.v x)
  rw [norm_mul,RCLike.norm_conj] at a
  have hp := o.pos x
  unfold p q
  rw [abs_mul,abs_of_pos (show 0<2*o.w x by positivity)]
  refine (mul_le_mul_of_nonneg_left a (by positivity : 0≤2*o.w x)).trans ?_
  linarith [mul_nonneg (by positivity : 0≤(1+|L|)*o.w x)
    (sq_nonneg (‖o.u x‖-‖o.v x‖))]

theorem lower (L x : ℝ) (slow : |o.r x| * (1+|L|) ≤ 1)
    (tilt : 2 ≤ L*(o.W x).im-(o.W x).re) :
    o.q x-(1+|L|)^2*(o.w x*‖o.F x‖^2) ≤ o.dp L x := by
  have a := size_proj L (conj (o.u x)*o.F x)
  have b := size_proj L (conj (o.u x)*o.v x)
  rw [norm_mul,RCLike.norm_conj] at a b
  have cr : |o.r x*proj L (conj (o.u x)*o.v x)| ≤ ‖o.u x‖*‖o.v x‖ := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (by positivity) slow
  have g : ‖o.u x‖^2+‖o.v x‖^2-(1+|L|)^2*‖o.F x‖^2 ≤
      2*(‖o.v x‖^2 + (L*(o.W x).im-(o.W x).re)*‖o.u x‖^2 +
      proj L (conj (o.u x)*o.F x) + o.r x*proj L (conj (o.u x)*o.v x)) := by
    linarith [(abs_le.mp cr).1,(abs_le.mp a).1,
      mul_le_mul_of_nonneg_right tilt (sq_nonneg ‖o.u x‖),
      sq_nonneg (‖o.u x‖-‖o.v x‖),sq_nonneg (‖o.u x‖-(1+|L|)*‖o.F x‖),
      sq_nonneg ‖o.u x‖]
  unfold q dp
  linarith [mul_le_mul_of_nonneg_left g (o.pos x).le]
end Oscillator

end

section

namespace Oscillator

variable (o : Oscillator)

theorem upper_inner {u v F W : ℂ} {K : ℝ} (h : ‖W‖ ≤ K) :
    |2*(conj v*(F+(1-W)*u)).re| ≤ (2+K)*(‖u‖^2+‖v‖^2)+‖F‖^2 := by
  have h0 := (norm_nonneg W).trans h
  have a : ‖F+(1-W)*u‖ ≤ ‖F‖+(1+K)*‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [norm_one];linarith)) (norm_nonneg _)) _
  rw [abs_mul, abs_of_pos (show 0<(2:ℝ) by norm_num)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  linarith [mul_le_mul_of_nonneg_left a (norm_nonneg v),sq_nonneg (‖v‖-‖F‖),
    sq_nonneg ‖u‖,
    mul_nonneg (show 0≤1+K by positivity) (sq_nonneg (‖u‖-‖v‖))]

theorem upper {K : ℝ} (x : ℝ) (br : |o.r x| ≤ K)
    (bb : |o.b x| ≤ K) (bw : ‖o.W x‖ ≤ K) :
    |o.dq x| ≤ (2+3*K)*o.q x+o.w x*‖o.F x‖^2 := by
  have m := (abs_sub (o.r x) (o.b x)).trans (add_le_add br bb)
  have n := (abs_add_le (o.r x) (o.b x)).trans (add_le_add br bb)
  unfold dq q
  rw [abs_mul, abs_of_pos (o.pos x)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (o.pos x).le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (abs_add_le _ _) (upper_inner bw)) (o.pos x).le).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖o.u x‖),abs_of_nonneg (sq_nonneg ‖o.v x‖)]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m
    (sq_nonneg ‖o.u x‖)) (o.pos x).le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n (sq_nonneg ‖o.v x‖)) (o.pos x).le]
end Oscillator

end

section

namespace Oscillator

def bound (A K : ℝ) : ℝ := ((2+3*K+1)*A+1)*(2+3*K+2)*A^2

theorem bound_pos {A K : ℝ} (ha : 0<A) (hk : 0≤K) : 0<bound A K := by
  unfold bound
  positivity

/-- A pointwise resolvent estimate, including the first derivative.
There is no dependence on a minimum weight, the period, or higher
derivatives of any coefficient. -/
theorem resolvent (o : Oscillator) {P K L E : ℝ} (period : P≠0)
    (pu : Function.Periodic o.u P) (pv : Function.Periodic o.v P)
    (pw : Function.Periodic o.w P) (hk : 0≤K)
    (br : ∀ x, |o.r x| ≤ K) (bb : ∀ x, |o.b x| ≤ K) (bw : ∀ x, ‖o.W x‖ ≤ K)
    (slow : ∀ x, |o.r x| * (1+|L|) ≤ 1)
    (tilt : ∀ x, 2 ≤ L*(o.W x).im-(o.W x).re)
    (source : ∀ x, o.w x*‖o.F x‖^2 ≤ E) :
    ∀ x, o.w x*(‖o.u x‖^2+‖o.v x‖^2) ≤ bound (1+|L|) K*E := by
  let a := 1+|L|
  have h : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have lo (x : ℝ) : o.q x - a^2*E ≤ o.dp L x := by
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (source x)
      (sq_nonneg a)) _) (o.lower L x (slow x) (tilt x))
  have hi (x : ℝ) : |o.dq x| ≤ (2+3*K)*o.q x+a^2*E := by
    have e : 0≤E := le_trans (mul_nonneg (o.pos x).le (sq_nonneg _)) (source x)
    refine (o.upper x (br x) (bb x) (bw x)).trans ?_
    exact add_le_add_right ((source x).trans
      (le_mul_of_one_le_left e (by nlinarith))) _
  intro x
  refine le_trans (TwoExtrema.envelope period (o.p_pe L pu pv pw) (o.q_pe pu pv pw)
    (o.p_d L) o.q_d (by positivity) (by positivity) (o.size L) lo hi x) ?_
  unfold bound a
  exact le_of_eq (by ring)
end Oscillator

end

end MigrationGeometry.Density
