import SolitonClassification.TurnBandPhysical
import SolitonClassification.ExactTurnPhysical

/-! # The comparison parameters -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- The independent parameter is a = 3 - 4 (T/π)^2 / 3. All constants in
the model are rational functions or positive square roots. -/
def X (a : ℝ) := (5-3*a)/4
def B (a : ℝ) := 5/3-a
def p : ℝ := 23/100
def q (a : ℝ) := 93/1000+3*a/100
def c (a : ℝ) := 747/1000+a/5
def j (a : ℝ) := 93/100-3*a/1000
def n : ℝ := 7/100
def H (a : ℝ) := B a+a*c a
def D (a : ℝ) := √(2*H a)
def W (a t : ℝ) := (p-q a*t)*t^3
def U (a t : ℝ) := X a*W a t/H a
def y (a t : ℝ) := √(1+a*U a t)
def L (a t : ℝ) := j a*t-n*X a*t^4
def P (a t : ℝ) := B a*t^2+a*L a t
def rho (a t : ℝ) := P a t/(D a*y a t)

def b₁ (a t : ℝ) := p*t*(15/4+(X a-21/4)*t^4)-
  q a*t^2*(6+(X a-8)*t^4)
def A (a t : ℝ) := c a*t^2+b₁ a t-L a t
def g (a t : ℝ) := j a*t^3-t^4-n*(15/4*t^2+(X a-21/4)*t^6)
def polyG (a t : ℝ) := H a*g a t+X a*W a t/2
def polyA (a t : ℝ) := H a*A a t+P a t*(X a*W a t/2-H a*g a t)/2

def source (a t : ℝ) := (H a*t^2+a*b₁ a t)/D a
def r₁ (a t : ℝ) := source a t-rho a t
def r₂ (a t : ℝ) := y a t*(1+a*g a t)-1
def δ (a t : ℝ) := U a t/(y a t*(1+y a t))-U a t/2

/-- A rectangular parameter domain. -/
structure Box (a t : ℝ) : Prop where
  lo : -(1/5) ≤ a
  hi : a ≤ 1/2
  zero : 0 ≤ t
  one : t ≤ 1

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Box
variable {a t : ℝ} (h : Box a t)
include h

theorem X_range : 7/8 ≤ X a ∧ X a ≤ 7/5 := by
  unfold X
  constructor <;> linarith [h.lo,h.hi]
theorem xp : 0 < X a := by linarith [h.X_range]
theorem j_range : 0.928 ≤ j a ∧ j a ≤ 0.931 := by
  unfold j
  constructor <;> linarith [h.lo,h.hi]
theorem q_range : 0.087 ≤ q a ∧ q a ≤ 0.108 := by
  unfold q
  constructor <;> linarith [h.lo,h.hi]
theorem H_range : 1.58 ≤ H a ∧ H a ≤ 1.73 := by
  unfold H B c
  constructor
  · nlinarith [h.hi,sq_nonneg (a-1/2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.lo) (sub_nonneg.mpr h.hi),h.lo]
theorem hp : 0 < H a := by linarith [h.H_range]
theorem D2 : D a^2 = 2*H a := Real.sq_sqrt (mul_pos two_pos h.hp).le
theorem D_range : 1.77 ≤ D a ∧ D a ≤ 1.87 := by
  have l : 0 ≤ D a := Real.sqrt_nonneg _
  constructor <;> nlinarith [h.D2,h.H_range]
theorem dp : 0 < D a := by linarith [h.D_range]

theorem W_range : 0 ≤ W a t ∧ W a t ≤ p-q a := by
  have u : 0 < q a := by linarith [h.q_range]
  have j : q a*t ≤ 0.108 := (mul_le_of_le_one_right u.le h.one).trans h.q_range.2
  have z : 0 ≤ p-q a*t := by unfold p;linarith
  refine ⟨mul_nonneg z (pow_nonneg h.zero 3),?_⟩
  have e : 0 ≤ p-q a*(1+t) := by unfold p;nlinarith [h.q_range]
  have i : t^3 ≤ t := by nlinarith [h.zero,h.one,mul_le_of_le_one_right h.zero h.one,
    mul_le_of_le_one_right (sq_nonneg t) h.one]
  unfold W
  apply (mul_le_mul_of_nonneg_left i z).trans
  linarith [mul_nonneg e (sub_nonneg.mpr h.one)]

theorem U_range : 0 ≤ U a t ∧ U a t ≤ 1/8 := by
  unfold U
  refine ⟨div_nonneg (mul_nonneg h.xp.le h.W_range.1) h.hp.le,?_⟩
  rw [div_le_iff₀ h.hp]
  by_cases b : 0 ≤ a
  · have f : X a ≤ 1.25 := by unfold X;linarith
    have g : p-q a ≤ 0.137 := by unfold p q;linarith
    linarith [mul_le_mul f (h.W_range.2.trans g) h.W_range.1 (by norm_num),h.H_range]
  have i : 5/3 ≤ H a := by unfold H B c;nlinarith
  have d : p-q a ≤ 0.143 := by unfold p;linarith [h.q_range]
  linarith [mul_le_mul h.X_range.2 (h.W_range.2.trans d) h.W_range.1 (by norm_num)]

end Box

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Box
variable {a t : ℝ} (h : Box a t)
include h

theorem U_pos_side (v : 0 ≤ a) : U a t ≤ 0.087*X a := by
  unfold U
  rw [div_le_iff₀ h.hp]
  have l : W a t ≤ 0.087*H a := by
    apply h.W_range.2.trans
    have j := h.H_range
    unfold p q
    linarith
  linarith [mul_le_mul_of_nonneg_left l h.xp.le]

theorem small : |a| * U a t^2 ≤ 0.004 := by
  rcases le_total a 0 with b|b
  · rw [abs_of_nonpos b]
    linarith [mul_le_mul (neg_le_neg h.lo) (pow_le_pow_left₀ h.U_range.1 h.U_range.2 2)
      (sq_nonneg _) (by norm_num)]
  rw [abs_of_nonneg b]
  rcases le_total a (1/3) with i|i
  · have j : U a t ≤ 0.109 := by
      have w := h.U_pos_side b
      unfold X at w
      linarith
    linarith [mul_le_mul i (pow_le_pow_left₀ h.U_range.1 j 2) (sq_nonneg _) (by norm_num)]
  have j : U a t ≤ 0.087 := by
    have w := h.U_pos_side b
    unfold X at w
    linarith
  linarith [mul_le_mul h.hi (pow_le_pow_left₀ h.U_range.1 j 2) (sq_nonneg _) (by norm_num)]

theorem root_range : 0.975 ≤ 1+a*U a t ∧ 1+a*U a t ≤ 1.0625 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.lo h.U_range.1,
    mul_le_mul_of_nonneg_right h.hi h.U_range.1,h.U_range]
theorem y2 : y a t^2 = 1+a*U a t := Real.sq_sqrt (by linarith [h.root_range])
theorem y_range : 0.98 ≤ y a t ∧ y a t ≤ 1.04 := by
  have z : 0 ≤ y a t := Real.sqrt_nonneg _
  constructor <;> nlinarith [h.y2,h.root_range]
theorem yp : 0 < y a t := by linarith [h.y_range]

theorem L_range : 0.82*t ≤ L a t ∧ L a t ≤ t := by
  have v : t^4 ≤ t := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=3) h.zero h.one) h.zero]
  have j := mul_le_mul h.X_range.2 v (pow_nonneg h.zero 4) (by norm_num)
  unfold L n
  constructor <;> linarith [mul_nonneg h.xp.le (pow_nonneg h.zero 4),h.zero,
    mul_le_mul_of_nonneg_right h.j_range.1 h.zero,mul_le_mul_of_nonneg_right h.j_range.2 h.zero]

theorem P_range : |P a t| ≤ 1.72 := by
  have f := mul_le_of_le_one_right h.zero h.one
  have m : 0 ≤ L a t := by linarith [h.L_range,h.zero]
  have d := h.L_range.2.trans h.one
  have z : 0 ≤ B a := by unfold B;linarith [h.hi]
  rw [P,abs_le]
  constructor
  · linarith [mul_nonneg z (sq_nonneg t),mul_le_mul_of_nonneg_right h.lo m]
  rw [sq]
  apply (add_le_add (mul_le_mul_of_nonneg_left f z) (le_refl (a*L a t))).trans
  rcases le_total 0 a with w|w
  · have j := mul_le_mul_of_nonneg_left h.L_range.2 w
    unfold B;linarith [h.one]
  have j := mul_le_mul_of_nonpos_left h.L_range.1 w
  unfold B
  linarith [h.one,mul_le_mul_of_nonneg_right h.lo h.zero]

theorem rho_bound : |rho a t| ≤ 1 := by
  have i := mul_pos h.dp h.yp
  rw [rho,abs_div,abs_of_pos i,div_le_iff₀ i]
  have j : 1.77*0.98 ≤ D a*y a t := mul_le_mul h.D_range.1 h.y_range.1 (by norm_num) h.dp.le
  linarith [h.P_range]

end Box

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Box.W_range
#print axioms ClosedSimilarity.Endpoint.Box.U_range
#print axioms ClosedSimilarity.Endpoint.Box.small
#print axioms ClosedSimilarity.Endpoint.Box.y_range
#print axioms ClosedSimilarity.Endpoint.Box.rho_bound
