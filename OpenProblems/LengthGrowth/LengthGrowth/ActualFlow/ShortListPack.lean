import LengthGrowth.ActualFlow.ShortExtraction
import LengthGrowth.ActualFlow.ShortCoefficients

/-! Integer Horner evaluators for low-to-high coefficient lists, including
arclength derivatives and reversals in the fixed degree 56. Padding is
applied after reversing the input, including for short or constant lists. -/

namespace LengthGrowth.RotatingFront.Short.Packed
open Polynomial

def listPack : List ℤ → ℤ
  | [] => 0
  | a :: l => a + packBase * listPack l

private def revAcc : List ℤ → ℤ → ℤ
  | [], u => u
  | a :: l, u => revAcc l (u * packBase + a)

def listPackRev (l : List ℤ) : ℤ :=
  revAcc l 0 * packBase^(57 - l.length)

private def weights : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a :: l, i => (i : ℤ) * a :: weights l (i+1)

/-- The local derivative, before multiplying by the physical step factor. -/
def derivList (l : List ℤ) : List ℤ := weights l.tail 1

def listPackDeriv (m : ℤ) (l : List ℤ) : ℤ := m * listPack (derivList l)
def listPackRevDeriv (m : ℤ) (l : List ℤ) : ℤ := m * listPackRev (derivList l)

theorem listPack_eq (l : List ℤ) : listPack l = (decode l).eval packBase := by
  induction l with
  | nil => simp [listPack, decode]
  | cons a l ih => simp [listPack, decode, ih]

private theorem weights_length (l : List ℤ) (i : ℕ) : (weights l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp [weights, ih]

theorem derivList_length (l : List ℤ) : (derivList l).length = l.length - 1 := by
  rw [derivList, weights_length, List.length_tail]

private theorem weights_decode (l : List ℤ) (i : ℕ) :
    decode (weights l i) = C (i:ℤ) * decode l + X * derivative (decode l) := by
  induction l generalizing i with
  | nil => simp [weights, decode]
  | cons a l ih =>
    rw [weights, decode, ih, decode, derivative_add, derivative_C, derivative_mul,
      derivative_X, Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul]
    ring

theorem derivList_decode (l : List ℤ) : decode (derivList l) = derivative (decode l) := by
  cases l with
  | nil => simp [derivList, weights, decode]
  | cons a l =>
    rw [derivList, List.tail_cons, weights_decode, decode, derivative_add, derivative_C,
      derivative_mul, derivative_X, Nat.cast_one, map_one, zero_add]

theorem listPackDeriv_eq (m : ℤ) (l : List ℤ) :
    listPackDeriv m l = (C m * derivative (decode l)).eval packBase := by
  rw [listPackDeriv, listPack_eq, derivList_decode, eval_mul, eval_C]

private theorem revAcc_add (l : List ℤ) (u : ℤ) :
    revAcc l u = u * packBase^l.length + revAcc l 0 := by
  induction l generalizing u with
  | nil => simp [revAcc]
  | cons a l ih =>
    rw [revAcc, revAcc, ih (u * packBase + a), zero_mul, zero_add, ih a,
      List.length_cons, pow_succ]
    ring

private theorem reverse_step (a : ℤ) {l : List ℤ} {n : ℕ} (h : l.length ≤ n+1) :
    reflect (n+1) (decode (a::l)) = C a * X^(n+1) + reflect n (decode l) := by
  have hd : (decode l).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [decode_coeff, List.getElem?_eq_none (show l.length ≤ j from h.trans hj)]
    rfl
  have hx : reflect 1 (X : ℤ[X]) = 1 := by
    simp
  rw [decode, reflect_add, reflect_C, mul_comm X (decode l),
    reflect_mul _ _ hd natDegree_X_le, hx, mul_one]

private theorem reverse_eq (l : List ℤ) (n : ℕ) (h : l.length ≤ n+1) :
    revAcc l 0 * packBase^(n+1-l.length) = (reflect n (decode l)).eval packBase := by
  induction l generalizing n with
  | nil => simp [revAcc, decode]
  | cons a l ih =>
    cases n with
    | zero =>
      have he : l = [] := by simpa using h
      subst l
      rw [decode, decode, mul_zero, add_zero, reflect_C, pow_zero, mul_one, eval_C]
      simp [revAcc]
    | succ n =>
      have hl : l.length ≤ n+1 := by simpa using h
      rw [reverse_step a hl, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← ih n hl,
        revAcc, zero_mul, zero_add, revAcc_add l a, List.length_cons,
        Nat.succ_sub_succ_eq_sub, add_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

theorem listPackRev_eq {l : List ℤ} (h : l.length ≤ 57) :
    listPackRev l = (reflect 56 (decode l)).eval packBase :=
  reverse_eq l 56 h

theorem listPackRevDeriv_eq (m : ℤ) {l : List ℤ} (h : l.length ≤ 57) :
    listPackRevDeriv m l =
      (reflect 56 (C m * derivative (decode l))).eval packBase := by
  have hd : (derivList l).length ≤ 57 := by rw [derivList_length]; omega
  rw [listPackRevDeriv, listPackRev_eq hd, derivList_decode, reflect_C_mul, eval_mul, eval_C]

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.listPack_eq
#print axioms LengthGrowth.RotatingFront.Short.Packed.listPackDeriv_eq
#print axioms LengthGrowth.RotatingFront.Short.Packed.listPackRev_eq
#print axioms LengthGrowth.RotatingFront.Short.Packed.listPackRevDeriv_eq
