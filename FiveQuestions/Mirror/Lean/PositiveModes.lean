module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Control coefficients of H = t exp B via its differentiated recurrence.
The exponentially small resonance is estimated along the real directions. -/
public noncomputable section
open Finset
namespace FiveQuestions.PositiveModes

variable {H B : ℕ → ℝ} {n h : ℕ} {K : ℝ}

def moment (H B : ℕ → ℝ) (h : ℕ) :=
  ∑ i ∈ Ico 1 h, (i:ℝ) * B i * H (h-i)

theorem split_moment (h1 : H 1 = 1) (hp : 1 ≤ h) :
    moment H B (h+1) =
      (∑ i ∈ Ico 1 h, (i:ℝ) * B i * H (h-i+1)) + (h:ℝ)*B h := by
  unfold moment
  rw [sum_Ico_succ_top hp,show h+1-h = 1 by omega,h1,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show h+1-i=h-i+1 by have := mem_Ico.mp hi; omega]

theorem adjacent (h1 : H 1 = 1) (hH : ∀ i, 0 ≤ H i)
    (hB : ∀ i, 0 ≤ B i) (hk : 0 ≤ K)
    (hb : ∀ i, 1 ≤ i → i ≤ n → B i ≤ K*H i)
    (he : ∀ i, 1 ≤ i → i ≤ n+1 → moment H B i = ((i:ℝ)-1)*H i)
    (hp : 1 ≤ h) (hn : h ≤ n) :
    H (h+1) ≤ K*h*H h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have hpos : 0 < (h:ℝ) := by exact_mod_cast hp
    have hs : (∑ i ∈ Ico 1 h, (i:ℝ)*B i*H (h-i+1)) ≤ K*h*moment H B h := by
      unfold moment
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
      have ht := ih (h-i) (by omega) (by omega) (by omega)
      have hl : K*((h-i:ℕ):ℝ) ≤ K*h :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le h i) hk
      have hq := ht.trans (mul_le_mul_of_nonneg_right hl (hH _))
      have hu := mul_le_mul_of_nonneg_left hq
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (hB i))
      exact hu.trans (le_of_eq (by ring))
    rw [he h hp (by omega)] at hs
    have ha := he (h+1) (by omega) (by omega)
    rw [split_moment h1 hp,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ha
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hs, ha, mul_le_mul_of_nonneg_left (hb h hp hn) hpos.le]

def square (H : ℕ → ℝ) (h : ℕ) :=
  ∑ i ∈ Ico 1 h, H i * H (h-i)

/-- Includes the last degree h = n, where B n can be zero. -/
theorem square_shift (h1 : H 1 = 1) (hH : ∀ i, 0 ≤ H i) (hk : 0 ≤ K)
    (ha : ∀ i, 1 ≤ i → i < h → H (i+1) ≤ K*i*H i)
    (hp : 1 ≤ h) (hc : square H h ≤ 16 * H h) :
    square H (h+1) ≤ (1+16*K*h)*H h := by
  unfold square
  rw [sum_Ico_succ_top hp,show h+1-h = 1 by omega,h1,mul_one]
  have hs : (∑ i ∈ Ico 1 h, H i * H (h+1-i)) ≤ K*h*square H h := by
    unfold square
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    rw [show h+1-i=h-i+1 by omega]
    have hl : K*((h-i:ℕ):ℝ) ≤ K*h :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le h i) hk
    have hq := (ha (h-i) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right hl (hH _))
    exact (mul_le_mul_of_nonneg_left hq (hH i)).trans (le_of_eq (by ring))
  linarith only [hs, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K*h)]

theorem pointwise (i k : ℕ) :
    2^k * (i:ℝ) ≤ 2^k * (k:ℝ) + 2^i := by
  rcases le_total i k with hi | hi
  · have hu := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ k by exact_mod_cast hi)
      (show (0:ℝ) ≤ 2^k by positivity)
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hj : (j:ℝ) ≤ 2^j := by
    have hu := Nat.lt_two_pow_self (n := j)
    exact_mod_cast hu.le
  rw [Nat.cast_add,pow_add,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by positivity))

/-- The first moment costs just a logarithm of the exponential moment.
Weight w i = [t^(h-1)] B^i / i! does not need to be normalized. -/
theorem logarithmic (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (k : ℕ) (hb : (∑ i ∈ s, 2^i*w i) ≤ 2^k*∑ i ∈ s, w i) :
    (∑ i ∈ s, (i:ℝ)*w i) ≤ ((k:ℝ)+1)*∑ i ∈ s, w i := by
  have hh : (2:ℝ)^k * (∑ i ∈ s, (i:ℝ)*w i) ≤
      2^k*k*(∑ i ∈ s, w i) + ∑ i ∈ s, 2^i*w i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have ht := mul_le_mul_of_nonneg_right (pointwise i k) (hw i hi)
    linarith only [ht]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^k by positivity)
  linarith only [hh,hb]

theorem phase_projection {x u s t c : ℝ} (h : s^2+t^2=1) :
    let b := t*x + s*c*u/2
    let a := t*c*u/2 - s*x
    2*s*x-c*t*u = -2*a ∧ 4*s^2*b = c*(2*s*u)-4*s*t*a := by
  intro b a
  dsimp [b,a]
  constructor
  · ring
  · linarith only [congrArg (fun y => 2*c*s*u*y) h]

theorem real_box {s C b a y H l : ℝ} (h : 4*s^2*b = y - 4*s*C*a)
    (hC : |C| ≤ 1) (hP : 0 ≤ H) (hl : l ≤ 1/4)
    (hy : |y-H| ≤ l*H) (ha : |4*s*a| ≤ l*H) :
    H/2 ≤ 4*s^2*b ∧ 4*s^2*b ≤ 2*H := by
  have hq : |4*s*C*a| ≤ l*H := by
    rw [show 4*s*C*a = 4*s*a*C by ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hC).trans ha
  have hx := mul_le_mul_of_nonneg_right hl hP
  constructor <;> linarith only [h,hP,hx,(abs_le.mp hy).1,(abs_le.mp hy).2,
    (abs_le.mp hq).1,(abs_le.mp hq).2]

#print axioms split_moment
#print axioms adjacent
#print axioms square_shift
#print axioms pointwise
#print axioms logarithmic
#print axioms phase_projection
#print axioms real_box
end FiveQuestions.PositiveModes
