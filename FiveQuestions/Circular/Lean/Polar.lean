module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Logarithmic orders in a pair of circular frequencies. -/
public noncomputable section
open Finset
namespace FiveQuestions.Polar

def QuadraticTrace (z : ℂ) (s : ℝ) : Prop :=
  Irrational s ∧ z.im ≠ 0 ∧ z^2 - (s : ℂ)*z + 1 = 0

theorem trace_irrational : Irrational (-5 / (2 * Real.sqrt 2)) := by
  have h := irrational_sqrt_two.ratCast_div (q := (-5:ℚ)/2) (by norm_num)
  push_cast at h
  have e : -5 / (2 * Real.sqrt 2) = -5 / 2 / Real.sqrt 2 := by ring
  rw [e]
  exact h

theorem double_row {z x y a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 1) (h₀ : a*x+d*y = 0) (h₁ : a*x+z*d*y = 0) :
    x = 0 ∧ y = 0 := by
  have h : (z-1)*d*y = 0 := by linear_combination h₁ - h₀
  have hy := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr hz) hd)
  rw [hy, mul_zero, add_zero] at h₀
  exact ⟨(mul_eq_zero.mp h₀).resolve_left ha, hy⟩

theorem affine {z : ℂ} {a b : ℝ} (hz : z.im ≠ 0)
    (h : (a:ℂ)*z+b = 0) : a = 0 ∧ b = 0 := by
  have hi := congrArg Complex.im h
  simp at hi
  have ha : a = 0 := hi.resolve_right hz
  simp [ha] at h
  exact ⟨ha, h⟩

theorem no_quadratic {z : ℂ} {s : ℝ} (h : QuadraticTrace z s) (p q : ℚ) :
    z^2 - (p:ℂ)*z - q ≠ 0 := by
  intro f
  obtain ⟨hi, hz, e⟩ := h
  have hh : (((s - (p:ℝ) : ℝ) : ℂ) * z + Complex.ofReal (-1 - (q:ℝ))) = 0 := by
    push_cast
    linear_combination f - e
  exact hi.ne_rat p (sub_eq_zero.mp (affine hz hh).1)

theorem no_cubic {z : ℂ} {s : ℝ} (h : QuadraticTrace z s) (a b c : ℚ) :
    z^3 + (a:ℂ)*z^2 + b*z + c ≠ 0 := by
  intro f
  obtain ⟨hi, hz, e⟩ := h
  have hh : (((s^2 - 1 + (a:ℝ)*s + (b:ℝ) : ℝ) : ℂ)*z +
      (((c:ℝ)-s-(a:ℝ) : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination f - (z+(s:ℂ)+(a:ℂ))*e
  have hc := (affine hz hh).2
  apply hi.ne_rat (c-a)
  push_cast
  linarith only [hc]

theorem last_row {z w : ℂ} {s : ℝ} (h : QuadraticTrace z s) (p q : ℚ)
    (e : (z^2 - (p:ℂ)*z - q)*w = 0) : w = 0 :=
  (mul_eq_zero.mp e).resolve_left (no_quadratic h p q)

theorem terminal_coeff {z : ℂ} {s : ℝ} (h : QuadraticTrace z s)
    (a p q c d e : ℚ) :
    (z-a) * (z^2-c*z-d) - e*(p*z+q) ≠ 0 := by
  have f := no_cubic h (-(c+a)) (a*c-d-e*p) (a*d-e*q)
  push_cast at f
  intro r
  apply f
  linear_combination r

/-- Order of the first surviving coordinate, and the final common order.
The earlier double rows have already been used to divide by z. -/
theorem two_missing {z x w : ℂ} {s : ℝ} (h : QuadraticTrace z s)
    (a p q c d e : ℚ)
    (hx : z*(z-a)*x = (p*z+q)*w)
    (hw : (z^2-c*z-d)*w = e*z*x) : x = 0 ∧ w = 0 := by
  have det := terminal_coeff h a p q c d e
  have u : ((z-a) * (z^2-c*z-d) - e*(p*z+q))*w = 0 := by
    linear_combination (z-a)*hw + (e:ℂ)*hx
  have t : ((z-a) * (z^2-c*z-d) - e*(p*z+q))*(z*x) = 0 := by
    linear_combination (z^2-c*z-d)*hx + (p*z+q)*hw
  have hn : z ≠ 0 := fun he => h.2.1 (by rw [he]; rfl)
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left det)).resolve_left hn,
    (mul_eq_zero.mp u).resolve_left det⟩

theorem residual_order {z : ℂ} (h : z.im ≠ 0) {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    (b:ℂ) - z*a ≠ 0 := by
  intro e
  have hx : (Complex.ofReal (a:ℝ)*z + Complex.ofReal (-(b:ℝ))) = 0 := by
    push_cast
    linear_combination -e
  exact ha (by exact_mod_cast (affine h hx).1)

theorem prefix_sum {n : ℕ} {w y : ℕ → ℂ} {b : ℂ} (h₀ : y 0 = 0)
    (h : ∀ i < n, y (i+1) - y i = b * w i) :
    y n = b * ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have s := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ, mul_add, ← s]
    linear_combination h n (Nat.lt_succ_self n)

theorem terminal_turn {a b w y : ℂ} (hw : w ≠ 0)
    (hy : a * y = b*w) (hz : y = 0) : b = 0 := by
  apply (mul_eq_zero.mp (show b*w = 0 by rw [← hy, hz, mul_zero])).resolve_right
  exact hw

#print axioms trace_irrational
#print axioms double_row
#print axioms affine
#print axioms no_quadratic
#print axioms no_cubic
#print axioms last_row
#print axioms terminal_coeff
#print axioms two_missing
#print axioms residual_order
#print axioms prefix_sum
#print axioms terminal_turn
end FiveQuestions.Polar
