import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MigrationGeometry.NormalJacobi.PackedProduct

/-- Signed digits in ascending powers. The width can be chosen separately
for each verified integer polynomial product. -/
def pack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::xs => a + B * pack B xs

private theorem small_multiple {B a k : ℤ} (pos : 0<B) (small : |a|<B)
    (eqn : a=B*k) : a=0 := by
  by_contra nonzero
  have kn : k≠0 := by intro h; simp [h] at eqn; exact nonzero eqn
  have one : 1≤|k| := by
    have := abs_pos.mpr kn
    omega
  have := mul_le_mul_of_nonneg_left one pos.le
  rw [eqn,abs_mul,abs_of_pos pos] at small
  linarith

/-- Equality at a single integer base represents coefficientwise equality
when every signed coefficient difference has magnitude less than this base.
The claim also holds for negative coefficients and terminal zero padding. -/
theorem pack_injective_of_close {B : ℤ} (pos : 0<B) {a b : List ℤ}
    (close : List.Forall₂ (fun u v => |u-v|<B) a b)
    (same : pack B a=pack B b) : a=b := by
  induction close with
  | nil => rfl
  | @cons a b l m h headTail ih =>
    change a+B*pack B l=b+B*pack B m at same
    have zero := small_multiple pos h (show a-b=B*(pack B m-pack B l) by rw [mul_sub]; linarith)
    have ab : a=b := by linarith
    have re : B*pack B l=B*pack B m := by linarith
    have tail := ih (mul_left_cancel₀ (ne_of_gt pos) re)
    rw [ab,tail]

def digits (n : ℕ) (a : ℕ→ℤ) : List ℤ := (List.range n).map a

private theorem digits_succ (n : ℕ) (a : ℕ→ℤ) :
    digits (n+1) a=a 0::digits n (fun i=>a (i+1)) := by
  simp [digits,List.range_succ_eq_map,List.map_map,Function.comp_def]

theorem pack_digits (B : ℤ) (n : ℕ) (a : ℕ→ℤ) :
    pack B (digits n a)=∑ i∈Finset.range n,a i*B^i := by
  induction n generalizing a with
  | zero => simp [digits,pack]
  | succ n ih =>
    rw [digits_succ,pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem digits_close {B : ℤ} (n : ℕ) (a b : ℕ→ℤ)
    (small : ∀ i<n, |a i-b i|<B) :
    List.Forall₂ (fun u v=>|u-v|<B) (digits n a) (digits n b) := by
  induction n generalizing a b with
  | zero => exact .nil
  | succ n ih =>
    rw [digits_succ,digits_succ]
    exact .cons (small 0 (by omega)) (ih _ _ (fun i hi=>small (i+1) (by omega)))

/-- One exact integer evaluation certifies an entire signed polynomial
identity under independent degree and coefficient-difference bounds. -/
theorem polynomial_eq_of_packed {P Q : Polynomial ℤ} {B : ℤ} {n : ℕ}
    (pos : 0<B) (degP : P.natDegree<n) (degQ : Q.natDegree<n)
    (small : ∀ i<n, |P.coeff i-Q.coeff i|<B) (check : P.eval B=Q.eval B) : P=Q := by
  have packedEq : pack B (digits n P.coeff)=pack B (digits n Q.coeff) := by
    rw [pack_digits,pack_digits,←Polynomial.eval_eq_sum_range' degP B,←Polynomial.eval_eq_sum_range' degQ B]
    exact check
  have coeffs := pack_injective_of_close pos (digits_close n _ _ small) packedEq
  ext i
  by_cases hi : i<n
  · have e := congrArg (fun l : List ℤ=>l[i]?) coeffs
    simpa [digits,hi] using e
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<i),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<i)]

/-- Two temporal/spatial indices have the same packed exponent only if both
coordinates coincide, once the spatial support lies in the stated interval. -/
theorem rectangular_index_injective {K t u k l : ℤ}
    (hk : -K≤k ∧ k≤K) (hl : -K≤l ∧ l≤K)
    (same : t*(2*K+1)+k=u*(2*K+1)+l) : t=u ∧ k=l := by
  let S:=2*K+1
  have pos : 0<S := by dsimp [S]; omega
  have small : |l-k|<S := abs_lt.mpr (by dsimp [S]; constructor <;> omega)
  change t*S+k=u*S+l at same
  have eqn : l-k=S*(t-u) := by rw [mul_sub,mul_comm S t,mul_comm S u]; linarith
  have zero := small_multiple pos small eqn
  have canc : t*S=u*S := by linarith
  exact ⟨mul_right_cancel₀ (ne_of_gt pos) canc, by linarith⟩

private theorem pack_step_bound (B : ℤ) (pos : 0<B) {n : ℕ} {a b : ℕ→ℤ}
    (h : |a 0-b 0|≤B-2)
    (tail : |pack B (digits n (fun i=>a (i+1)))-pack B (digits n (fun i=>b (i+1)))|≤B^n-1) :
    |pack B (digits (n+1) a)-pack B (digits (n+1) b)|≤B^(n+1)-2 := by
  rw [digits_succ,digits_succ,pack,pack]
  set p:=pack B (digits n (fun i=>a (i+1)))
  set q:=pack B (digits n (fun i=>b (i+1)))
  change |p-q|≤B^n-1 at tail
  rw [show a 0+B*p-(b 0+B*q)=a 0-b 0+B*(p-q) by ring]
  calc
    _ ≤ |a 0-b 0|+|B*(p-q)| := abs_add_le .. 
    _ ≤ (B-2)+B*(B^n-1) := by rw [abs_mul,abs_of_pos pos]; exact add_le_add h (mul_le_mul_of_nonneg_left tail pos.le)
    _ = _ := by rw [pow_succ]; ring

private theorem pack_range_bound (B : ℤ) (pos : 0<B) (n : ℕ) (a b : ℕ→ℤ)
    (h : ∀i<n,|a i-b i|≤B-2) :
    |pack B (digits n a)-pack B (digits n b)|≤B^n-1 := by
  induction n generalizing a b with
  | zero => simp [digits,pack]
  | succ n ih =>
    exact (pack_step_bound B pos (h 0 (by omega)) (ih _ _ (fun i hi=>h (i+1) (by omega)))).trans (by omega)

/-- A cyclic equality suffices when the digit bounds leave one extra unit
of room. This excludes an undetected multiple of the modulus. -/
theorem polynomial_eq_of_cyclic {P Q : Polynomial ℤ} {B : ℤ} {n : ℕ}
    (base : 2≤B) (degP : P.natDegree<n) (degQ : Q.natDegree<n)
    (small : ∀i<n,|P.coeff i-Q.coeff i|≤B-2)
    (check : P.eval B ≡ Q.eval B [ZMOD B^n-1]) : P=Q := by
  have pos : 0<B := by omega
  have same : P.eval B=Q.eval B := by
    cases n with
    | zero => omega
    | succ m =>
      have tail := pack_range_bound B pos m (fun i=>P.coeff (i+1)) (fun i=>Q.coeff (i+1))
        (fun i hi=>small (i+1) (by omega))
      have bound := pack_step_bound B pos (small 0 (by omega)) tail
      rw [pack_digits,pack_digits,←Polynomial.eval_eq_sum_range' degP B,←Polynomial.eval_eq_sum_range' degQ B] at bound
      obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp check
      have modulus : 0<B^(m+1)-1 := by have := abs_nonneg (P.eval B-Q.eval B); omega
      have narrow : |Q.eval B-P.eval B|<B^(m+1)-1 := by rw [abs_sub_comm]; omega
      have zero := small_multiple modulus narrow hs
      omega
  exact polynomial_eq_of_packed pos degP degQ (fun i hi=>by have := small i hi; omega) same

end MigrationGeometry.NormalJacobi.PackedProduct
#print axioms MigrationGeometry.NormalJacobi.PackedProduct.polynomial_eq_of_packed
#print axioms MigrationGeometry.NormalJacobi.PackedProduct.polynomial_eq_of_cyclic
