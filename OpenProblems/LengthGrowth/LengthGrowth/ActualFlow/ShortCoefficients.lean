import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Int.Order.Basic

/-! Decode low-to-high integer coefficient lists. The input tests use only
integers and lists, independently of polynomial evaluation in the proof. -/

namespace LengthGrowth.RotatingFront.Short.Packed
open Polynomial

noncomputable def decode : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * decode l

theorem decode_coeff (l : List ℤ) (j : ℕ) :
    (decode l).coeff j = l[j]?.getD 0 := by
  induction l generalizing j with
  | nil => simp [decode]
  | cons a l ih =>
    cases j with
    | zero => simp [decode]
    | succ j =>
      rw [decode, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

theorem decode_degree {l : List ℤ} (h : l.length ≤ 57) : (decode l).natDegree ≤ 56 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [decode_coeff, List.getElem?_eq_none (show l.length ≤ j from h.trans hj)]
  rfl

def smallList (l : List ℤ) : Prop :=
  l.length ≤ 57 ∧ l.all (fun a => decide (|a| ≤ 4*2^128)) = true

instance (l : List ℤ) : Decidable (smallList l) := by
  unfold smallList
  infer_instance

theorem decode_small {l : List ℤ} (h : smallList l) (j : ℕ) :
    |(decode l).coeff j| ≤ 4*2^128 := by
  rw [decode_coeff]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]
    exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.getElem_mem hj))
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    decide

theorem decode_eval_one (l : List ℤ) : (decode l).eval 1 = l.sum := by
  induction l with
  | nil => simp [decode]
  | cons a l ih => simp [decode, ih]

theorem decode_eval_zero (l : List ℤ) : (decode l).eval 0 = l.headD 0 := by
  cases l <;> simp [decode]

#print axioms decode_degree
#print axioms decode_coeff
#print axioms decode_small
#print axioms decode_eval_one
#print axioms decode_eval_zero

end LengthGrowth.RotatingFront.Short.Packed
