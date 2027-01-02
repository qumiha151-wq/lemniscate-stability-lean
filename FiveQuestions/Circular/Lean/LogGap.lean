module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Factorial division, simultaneous choice of order and scale, and
transfer of local lower bounds in the growing-gap theorem. -/
public noncomputable section
open Nat
namespace FiveQuestions.LogGap

theorem factorial_shift (j k d : ℕ) (h : j ≤ k) :
    k.factorial * (j+d).factorial ≤ j.factorial * (k+d).factorial := by
  induction d with
  | zero => simp [mul_comm]
  | succ d ih =>
    rw [← add_assoc, ← add_assoc, factorial_succ, factorial_succ,
      ← mul_assoc, ← mul_assoc, mul_comm k.factorial, mul_comm j.factorial,
      mul_assoc, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- Removing a fixed leading monomial in the first variable preserves
the factorial bounds uniformly in every input index k. -/
theorem factorial_ratio {j k l : ℕ} (h : j ≤ k) (hl : j ≤ l) :
    (k.factorial : ℝ) / (k+l-j).factorial ≤
      (j.factorial : ℝ) / l.factorial := by
  have a : 0 < ((k+l-j).factorial : ℝ) := by exact_mod_cast factorial_pos _
  have b : 0 < (l.factorial : ℝ) := by exact_mod_cast factorial_pos _
  rw [div_le_div_iff₀ a b]
  have f := factorial_shift j k (l-j) h
  rw [Nat.add_sub_of_le hl, show k+(l-j)=k+l-j by omega] at f
  exact_mod_cast f

theorem factorial_product (j k : ℕ) :
    j.factorial * k.factorial ≤ (j+k).factorial := by
  simpa [mul_comm, add_comm] using factorial_shift 0 j k (Nat.zero_le _)

theorem two_counts {p q n : ℕ} (h : min p q ≤ n + 1) :
    p + q ≤ 2*n + 2 + (p-q) + (q-p) := by omega

theorem product_scales {a d e : ℝ} (ha : 0 < a) (hs : a^2*d = e) :
    e/a = a*d := by
  rw [div_eq_iff ha.ne', ← hs]
  ring

theorem small_parameter {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    let a := Real.sqrt (e/d)
    0 < a ∧ a^2*d = e ∧ e/a = a*d ∧ (a*d)^2 = e*d := by
  dsimp
  have ha : 0 < Real.sqrt (e/d) := by positivity
  have hs : Real.sqrt (e/d)^2*d = e := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
  exact ⟨ha, hs, product_scales ha hs, by rw [mul_pow, sq d, ← mul_assoc, hs]⟩

/-- This provides both inequalities needed to use the same integer order
for the genuine flow and for the algebra of the truncated series. -/
theorem choose_order {a d M : ℝ} (ha : 0 < a) (hd : 1 ≤ d) (hm : 1 ≤ M)
    (h : 4 * M^2 * a*d < 1) :
    let n := ⌊Real.sqrt (d/a)⌋₊
    M*d < (n:ℝ) ∧ M*a*n < 1 := by
  let x := Real.sqrt (d/a)
  let n := ⌊x⌋₊
  change M*d < (n:ℝ) ∧ M*a*n < 1
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2*a=d := by
    dsimp [x]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ha.ne']
  have hs : (2*M*d)^2 < x^2 := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_right h (by linarith : 0 < d)]
  have hh : 2*M*d < x := by nlinarith
  have hi : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : (M*a*x)^2 < 1 := by
    have hid : (M*a*x)^2 = M^2*a*d := by rw [← he]; ring
    rw [hid]
    linarith only [h]
  have hlo := Nat.floor_le hx
  have hM : 0 ≤ M*a := by positivity
  constructor
  · nlinarith only [hh, hi, one_le_mul_of_one_le_of_one_le hm hd]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlo hM) (by nlinarith)

theorem clock_pivot {t r v dh dl da : ℝ} (hr : r ≠ 0)
    (h : t*(dh-dl) = r*v) : da + t*(dh-dl)/r = da + v := by
  rw [h, mul_div_cancel_left₀ _ hr]

theorem target_transfer {v loss scale amp peak : ℝ}
    (ha : 0 < amp)
    (hb : amp * scale + loss < v)
    (hi : v ≤ amp * peak + loss) : scale < peak := by
  by_contra! h
  linarith only [hb, hi, mul_le_mul_of_nonneg_left h ha.le]

theorem center_cluster {E : Type*} [PseudoMetricSpace E]
    (a b y : E) {u : ℝ} (h₁ : dist a y < 2*u) (h₂ : dist b y < 2*u) :
    dist a b < 4*u := by
  have h := dist_triangle a y b
  rw [dist_comm y b] at h
  linarith

/-- Sequential contradiction gives one fixed positive product threshold
and one count bound, including nondifferentiably labelled roots. -/
theorem uniform_threshold {A : Type*} (small large : A → ℝ)
    (ok : ℕ → A → Prop)
    (excl : ∀ f : ℕ → A, (∀ i : ℕ, (i:ℝ) ≤ large (f i)) →
      (∀ i : ℕ, small (f i) ≤ 1/((i:ℝ)+1)) →
      ¬ (∀ i, ¬ ok i (f i))) :
    ∃ i : ℕ, ∀ x, (i:ℝ) ≤ large x → small x ≤ 1/((i:ℝ)+1) → ok i x := by
  by_contra! bad
  choose f hf hs hb using bad
  exact excl f hf hs hb

#print axioms factorial_shift
#print axioms factorial_ratio
#print axioms factorial_product
#print axioms two_counts
#print axioms product_scales
#print axioms small_parameter
#print axioms choose_order
#print axioms clock_pivot
#print axioms target_transfer
#print axioms center_cluster
#print axioms uniform_threshold
end FiveQuestions.LogGap
