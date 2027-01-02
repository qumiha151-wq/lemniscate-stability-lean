module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A single surviving harmonic in a two-gap elimination.
The sequences encode derivatives at zero, over any characteristic-zero field.
-/
public noncomputable section
open Finset
namespace FiveQuestions.Harmonic

variable {K : Type*} [Field K]

def shift (x : K) (f : ℕ → K) (i : ℕ) := f (i+1) - x * f i

def op (x : K) : ℕ → (ℕ → K) → (ℕ → K)
  | 0, f => f
  | n+1, f => shift x (op x n f)

theorem shift_zero (x : K) : shift x 0 = 0 := by
  funext i
  simp [shift]

theorem op_zero (x : K) (n : ℕ) : op x n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [op, ih, shift_zero]

theorem op_add (x : K) (n m : ℕ) (f : ℕ → K) :
    op x (n+m) f = op x m (op x n f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, op, ih, op]

theorem op_shift (x y : K) (n : ℕ) (f : ℕ → K) :
    op x n (shift y f) = shift y (op x n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [op, ih, op]
    funext i
    simp only [shift]
    ring

theorem op_comm (x y : K) (n m : ℕ) (f : ℕ → K) :
    op x n (op y m f) = op y m (op x n f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [op, op_shift, ih, op]

theorem op_scalar (x c : K) (n : ℕ) (f : ℕ → K) :
    op x n (c • f) = c • op x n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [op, ih, op]
    funext i
    simp only [shift, Pi.smul_apply, smul_eq_mul]
    ring

theorem op_sum {ι : Type*} (x : K) (n : ℕ) (s : Finset ι) (f : ι → ℕ → K) :
    op x n (∑ i ∈ s, f i) = ∑ i ∈ s, op x n (f i) := by
  induction n with
  | zero => simp [op]
  | succ n ih =>
    simp only [op, ih]
    funext j
    simp only [shift, Finset.sum_apply, mul_sum, sum_sub_distrib]

/-- Killing one frequency is injective on every different frequency. -/
theorem inject {x y : K} (h : x ≠ y) {n m : ℕ} {f : ℕ → K}
    (hx : op x n f = 0) (hy : op y m f = 0) : f = 0 := by
  induction n generalizing m f with
  | zero => exact hx
  | succ n ih =>
    have h' : shift x f = 0 := by
      apply ih (m := m)
      · rw [op_shift]
        exact hx
      · rw [op_shift, hy, shift_zero]
    have hg (j : ℕ) : op y j f = (x-y)^j • f := by
      induction j with
      | zero => simp [op]
      | succ j hj =>
        rw [op, hj]
        funext i
        have eq := congrFun h' i
        simp [shift, sub_eq_zero] at eq
        simp only [shift, Pi.smul_apply, smul_eq_mul, eq, pow_succ]
        ring
    rw [hg] at hy
    exact (smul_eq_zero.mp hy).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h))

/-- In a vanishing finite sum, each polynomial times exponential
must have all derivatives zero. -/
theorem separate (s : Finset K) (n : ℕ) (f : K → ℕ → K)
    (hf : ∀ x ∈ s, op x n (f x) = 0)
    (hz : ∑ x ∈ s, f x = 0) : ∀ x ∈ s, f x = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ (x) (hx : x ∈ s) : f x = 0 := by
      have h₂ : ∀ x ∈ s, op x n (op a n (f x)) = 0 := by
        intro y hy
        rw [op_comm, hf y (mem_insert_of_mem hy), op_zero]
      have h₃ := congrArg (op a n) hz
      rw [op_sum, sum_insert ha, hf a (mem_insert_self ..), zero_add, op_zero] at h₃
      exact inject (ne_of_mem_of_not_mem hx ha)
        (hf x (mem_insert_of_mem hx)) (ih (fun y => op a n (f y)) h₂ h₃ x hx)
    rw [sum_insert ha, sum_eq_zero h₁, add_zero] at hz
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hz
    · exact h₁ x h

/-- Derivative number i of (t^j / j!) exp(x t), evaluated at zero. -/
def jet (x : K) (j i : ℕ) : K := i.choose j * x^(i-j)

theorem jet_step (x : K) (j : ℕ) : shift x (jet x (j+1)) = jet x j := by
  funext i
  simp only [shift, jet, Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add]
  by_cases h : i < j+1
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · have e : i - j = i - (j+1) + 1 := by omega
    rw [e, pow_succ]
    ring

theorem jet_kill (x : K) (j : ℕ) : op x (j+1) (jet x j) = 0 := by
  induction j with
  | zero =>
    funext i
    simp [op, shift, jet, pow_succ, mul_comm]
  | succ j ih =>
    rw [op, ← op_shift, jet_step, ih]

def packet (x : K) (n : ℕ) (c : ℕ → K) :=
    ∑ j ∈ range n, c j • jet x j

theorem packet_kill (x : K) (n : ℕ) (c : ℕ → K) : op x n (packet x n c) = 0 := by
  unfold packet
  rw [op_sum]
  apply sum_eq_zero
  intro j hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (mem_range.mp hj))
  rw [op_scalar, hk, op_add, jet_kill, op_zero, smul_zero]

theorem packet_nonzero {x : K} {n j : ℕ} {c : ℕ → K} (hj : j < n)
    (h : c j ≠ 0) (hl : ∀ i < j, c i = 0) : packet x n c ≠ 0 := by
  intro he
  have e := congrFun he j
  rw [packet, Finset.sum_apply, sum_eq_single_of_mem j (mem_range.mpr hj)] at e
  · simp [jet, h] at e
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with l | l
    · simp [hl i l]
    · simp [jet, Nat.choose_eq_zero_of_lt l]

theorem harmonic_survives (s : Finset K) (n : ℕ) (c : K → ℕ → K)
    {x : K} (hx : x ∈ s) {j : ℕ} (hj : j < n) (h : c x j ≠ 0)
    (hl : ∀ i < j, c x i = 0) :
    ∑ y ∈ s, packet y n (c y) ≠ 0 := by
  intro he
  have hh := separate s n (fun y => packet y n (c y))
    (fun y _ => packet_kill y n (c y)) he x hx
  exact packet_nonzero hj h hl hh

/-- Multiplicities of the four frequencies in the first and second gap.
Only the trace relation is allowed. -/
theorem pure_four {p a b c d a' b' c' d' : ℕ} {j : ℤ}
    (hx : (a:ℤ)-a' = j)
    (hy : (b:ℤ)-b' = p+j)
    (hz : (c:ℤ)-c' = -j)
    (hw : (d:ℤ)-d' = -j) :
    (a = 0 ∧ b = p ∧ c = 0 ∧ d = 0 ∧ a'+b'+c'+d' = 0) ∨
    p < a+b+c+d := by omega

theorem pure_two {p a b a' b' : ℕ} (hx : a = a') (hy : b = p+b') :
    (a = 0 ∧ b = p ∧ a'+b' = 0) ∨ p < a+b := by omega

theorem larger_weight {a b p : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (h : p < a) : (p:ℝ)*s < a*s + b*t := by
  have ha : (p:ℝ) < a := by exact_mod_cast h
  exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right ha hs)
    (mul_nonneg (Nat.cast_nonneg _) ht)

/-- A coefficient in the constant field cannot reproduce the linear drift
of a free time variable with a nonzero slope. -/
theorem drift {E : Type*} [Field E] [Algebra K E]
    {z : E} (hz : ∀ r : K, z ≠ algebraMap K E r)
    {c : K} (hc : c ≠ 0) (D r : K) :
    algebraMap K E r ≠ algebraMap K E c * (algebraMap K E D + z) := by
  intro e
  apply hz (r/c-D)
  rw [map_sub, map_div₀, e, mul_div_cancel_left₀]
  · ring
  · exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hc

#print axioms shift_zero
#print axioms op_zero
#print axioms op_add
#print axioms op_shift
#print axioms op_comm
#print axioms op_scalar
#print axioms op_sum
#print axioms inject
#print axioms separate
#print axioms jet_step
#print axioms jet_kill
#print axioms packet_kill
#print axioms packet_nonzero
#print axioms harmonic_survives
#print axioms pure_four
#print axioms pure_two
#print axioms larger_weight
#print axioms drift
end FiveQuestions.Harmonic
