module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The first integral, exact reversible transfer and a cubic obstruction.
The analytic conjugacy and interval calculation are separate inputs. -/
public noncomputable section
open Set Finset
namespace FiveQuestions.CubicTransfer

theorem product_constant {x y w : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (w t*x t) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (-w t*y t) t) :
    x b*y b = x a*y a := by
  have h (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => x s*y s) 0 t := by
    convert (hx t ht).mul (hy t ht) using 1
    <;> first | rfl | ring
  apply constant_of_has_deriv_right_zero
    (f := fun t => x t*y t)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt) _ b ⟨hab, le_rfl⟩
  exact fun t ht => (h t (mem_Icc_of_Ico ht)).hasDerivWithinAt

theorem divisor {A B x y : ℝ} (ha : 0 ≤ A) (hb : A ≤ B) :
    (A*(|x|+|y|))^2 ≤ (A*(x+y))^2+(B*(x-y))^2 := by
  have e : (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
    nlinarith only [sq_abs x, sq_abs y, sq_nonneg (|x|-|y|)]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg A),
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha hb 2) (sq_nonneg (x-y))]

theorem contraction_bounds :
    let a : ℝ := 1/3000
    let m := 50*(5*a/4)^2
    let d := 100*(5*a/4)
    m/a < 27/1000 ∧ (1:ℝ) < (28/100-2*(27/1000))*(9/2) ∧
    (9/2)*m < a/4 ∧ (9/2)*d+m*(9/2)^2*2*d/a < 1/4 := by norm_num

theorem reversal (F : ℝ → ℝ) (h : StrictMono F) (hr : ∀ x, F (F x) = x) (x : ℝ) :
    F x = x := by
  rcases lt_trichotomy (F x) x with h₁|h₁|h₁
  · have hh := h h₁
    rw [hr] at hh
    exact False.elim ((lt_asymm h₁) hh)
  · exact h₁
  · have hh := h h₁
    rw [hr] at hh
    exact False.elim ((lt_asymm h₁) hh)

def adjusted (F : ℝ → ℝ → ℝ → ℝ) (s t w : ℝ) := F 0 s (F s t (F t 0 w))

theorem zero_planes {F : ℝ → ℝ → ℝ → ℝ}
    (hinv : ∀ s t w, F s t (F t s w) = w) (hm : ∀ t, StrictMono (F t t))
    (s t w : ℝ) : adjusted F 0 t w = w ∧ adjusted F s 0 w = w ∧
      adjusted F s s w = w := by
  have h (z u : ℝ) := reversal (F z z) (hm z) (hinv z z) u
  unfold adjusted
  exact ⟨by rw [h 0,hinv], by rw [h 0,hinv], by rw [h s,hinv]⟩

/-- Each homogeneous jet vanishes on the axes and the diagonal.
The first surviving jet has a single scalar coefficient. -/
theorem cubic {a b c d e f g h i : ℝ}
    (hx : a=0 ∧ c=0 ∧ f=0)
    (hy : b=0 ∧ e=0 ∧ i=0)
    (ht : c+d+e=0 ∧ f+g+h+i=0) (s t : ℝ) :
    a*s+b*t+c*s^2+d*s*t+e*t^2+f*s^3+g*s^2*t+h*s*t^2+i*t^3 =
        g*s*t*(s-t) := by
  rcases hx with ⟨rfl,rfl,rfl⟩
  rcases hy with ⟨rfl,rfl,rfl⟩
  have hd : d = 0 := by linarith [ht.1]
  have hh : h = -g := by linarith [ht.2]
  rw [hd,hh]
  ring

theorem exact_balance {ι : Type*} [Fintype ι]
    (perm : Equiv.Perm ι) (edge : ι → ℂ) (read : ι → ℂ → ℝ)
    (D W : ι → ℝ) (b : ℝ) (h : ∀ i, read (perm i) (edge i) -
       read (perm i) (edge (perm i)) = D (perm i) - W (perm i)*b) :
    (∑ i, W i)*b =
       ∑ i, D i + ∑ i, (read i (edge i) - read (perm i) (edge i)) := by
  have hh : (∑ i, (read (perm i) (edge i) - read (perm i) (edge (perm i)))) =
       ∑ i, (D (perm i) - W (perm i)*b) := sum_congr rfl (fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,
    Equiv.sum_comp perm (fun i => read i (edge i)),
    Equiv.sum_comp perm D,
    Equiv.sum_comp perm (fun i => W i*b),← sum_mul] at hh
  rw [sum_sub_distrib]
  linarith only [hh]

theorem open_three {u v a B b d e : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0)
    (he : |e| < d) (hB : 0 < B)
    (h : B*b = a*u*v*(u-v)*(d+e)) :
    b = 0 ↔ u = v := by
  have hp : 0 < d+e := by linarith only [(abs_lt.mp he).1]
  constructor
  · intro hb
    rw [hb,mul_zero] at h
    have h₁ := (mul_eq_zero.mp h.symm).resolve_right hp.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left
      (mul_ne_zero (mul_ne_zero ha hu) hv))
  · intro he'
    rw [he',sub_self,mul_zero,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hB.ne'

theorem separated_price {u v : ℝ} (h : 2*|v| ≤ |u|) :
    |u|^2*|v|/2 ≤ |u*v*(u-v)| := by
  have he : |u| ≤ |u-v|+|v| := by simpa using abs_add_le (u-v) v
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left
    (show |u| ≤ 2*|u-v| by linarith) (mul_nonneg (abs_nonneg u) (abs_nonneg v))]

theorem single_source {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (j : ι)
    {B b : ℝ} (h : B*b = ∑ i, w i)
    (h₁ : ∑ i ∈ Finset.univ.erase j, |w i| < |w j|) : b ≠ 0 := by
  by_contra h₀
  rw [h₀,mul_zero,← add_sum_erase _ w (mem_univ j)] at h
  have he : w j = -(∑ i ∈ Finset.univ.erase j, w i) := by linarith only [h]
  have hh := congrArg abs he
  rw [abs_neg] at hh
  rw [hh] at h₁
  exact (not_lt_of_ge (abs_sum_le_sum_abs _ _)) h₁

#print axioms product_constant
#print axioms divisor
#print axioms contraction_bounds
#print axioms reversal
#print axioms zero_planes
#print axioms cubic
#print axioms exact_balance
#print axioms open_three
#print axioms separated_price
#print axioms single_source
end FiveQuestions.CubicTransfer
