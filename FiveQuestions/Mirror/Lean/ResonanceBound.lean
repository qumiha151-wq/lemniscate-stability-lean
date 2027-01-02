module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Uniform control of the first allowed Fourier coefficient.
The coefficient of degree p in exp((1-h)X)/(1-cX) is represented
by the recurrence after multiplying through by 1-cX. -/
public noncomputable section
open Finset
namespace FiveQuestions.ResonanceBound

def coef (h c : ℝ) : ℕ → ℝ
  | 0 => 1
  | p+1 => (1-h)^(p+1) / ((p+1).factorial : ℝ) + c * coef h c p

theorem decay (p : ℕ) {h : ℝ} (hh : h ≤ 1) :
    (1+(p:ℝ)*h)*(1-h)^p ≤ 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    push_cast
    have hn := mul_nonneg (show 0 ≤ (p:ℝ)+1 by positivity)
      (mul_nonneg (sq_nonneg h) (pow_nonneg (sub_nonneg.mpr hh) p))
    linarith only [ih,hn]

/-- A linear reserve for all degrees with p*h at most one. -/
theorem reserve (p : ℕ) {h : ℝ} (hh : h ≤ 1) (hp : (p:ℝ)*h ≤ 1)
    (h0 : 0 ≤ h) : (1-h)^p + (p:ℝ)*h/2 ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+(p:ℝ)*h by positivity)
  have ht := mul_nonneg (show 0 ≤ (p:ℝ)*h by positivity) (sub_nonneg.mpr hp)
  linarith only [decay p hh,ht]

theorem scaled_recursion (p : ℕ) (h c : ℝ) :
    ((p+1).factorial : ℝ) * coef h c (p+1)
    = (1-h)^(p+1) + c*((p:ℝ)+1)*((p.factorial : ℝ)*coef h c p) := by
  rw [coef, mul_add, mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_ne_zero (p+1)))]
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- Includes the whole convolution with the geometric series. -/
theorem geometric_majorant {h c : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1)
    (hc : 0 ≤ c) (hc' : 2*c ≤ h) (p : ℕ) (hp : (p:ℝ)*h ≤ 1) :
    (p.factorial : ℝ) * coef h c p ≤ 1 := by
  induction p with
  | zero => simp [coef]
  | succ p ih =>
    rw [scaled_recursion]
    have ht := reserve (p+1) hh hp h0
    push_cast at hp ht
    have hh' := ih (by linarith only [hp,h0])
    have hn : 0 ≤ (p:ℝ)+1 := by positivity
    linarith only [ht, mul_le_mul_of_nonneg_right hc' hn,
      mul_le_mul_of_nonneg_left hh' (mul_nonneg hc hn)]

/-- The comparison is degree-independent once the upper degree and h
obey the smallness condition. -/
theorem absorption {h c : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/2)
    (hc : 0 ≤ c) (hc' : 2*c ≤ h) (p : ℕ) (hp : (p:ℝ)*h ≤ 1) :
    (1+c)*((p.factorial : ℝ)*coef h c p) ≤ (1-h)*(1+4*h) := by
  have h₁ := geometric_majorant h0 (by linarith only [hh]) hc hc' p hp
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+c by positivity),
    mul_nonneg h0 (sub_nonneg.mpr hh), h0, hc']

theorem inflation (p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1-(p:ℝ)*u)*(1+u)^p ≤ 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    push_cast
    have hn : 0 ≤ ((p:ℝ)+1)*(u^2*(1+u)^p) := by positivity
    linarith only [ih,hn]

theorem relative_error (p : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : (p:ℝ)*u ≤ 1/2) :
    (1+u)^p-1 ≤ 2*(p:ℝ)*u := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-(p:ℝ)*u by linarith only [hp])
  have hn := mul_nonneg (show 0 ≤ (p:ℝ)*u by positivity) (sub_nonneg.mpr hp)
  linarith only [inflation p hu, hn]

/-- Absorb every allowed product of smaller harmonics, for a polynomial
with arbitrary nonnegative coefficients. -/
theorem positive_sum {h c : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/2)
    (hc : 0 ≤ c) (hc' : 2*c ≤ h) (n : ℕ) (hn : (n:ℝ)*h ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ p ∈ range (n+1), (1+c)*((p.factorial : ℝ)*coef h c p)*a p) ≤
      (1-h)*(1+4*h)*(∑ p ∈ range (n+1), a p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' : (p:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hp)
  exact mul_le_mul_of_nonneg_right (absorption h0 hh hc hc' p
    ((mul_le_mul_of_nonneg_right hp' h0).trans hn)) (ha p)

#print axioms decay
#print axioms reserve
#print axioms scaled_recursion
#print axioms geometric_majorant
#print axioms absorption
#print axioms inflation
#print axioms relative_error
#print axioms positive_sum
end FiveQuestions.ResonanceBound
