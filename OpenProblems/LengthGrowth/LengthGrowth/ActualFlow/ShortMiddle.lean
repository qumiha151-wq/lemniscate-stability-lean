import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Polynomial Finset

/-! Signed extraction of a middle coefficient by rounded Euclidean division.
No native arithmetic oracle is used. The stronger parity-free bound
allows the same operation for odd bases as well. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Short.Middle

def mass (P : ℤ[X]) : ℤ := ∑ i ∈ P.support, |P.coeff i|

theorem mass_nonneg (P : ℤ[X]) : 0 ≤ mass P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_mass (P : ℤ[X]) (n : ℕ) : |P.coeff n| ≤ mass P := by
  by_cases h : P.coeff n = 0
  · simpa [h] using mass_nonneg P
  exact single_le_sum (f := fun i => |P.coeff i|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.mpr h)

private theorem split_eval (P : ℤ[X]) (B : ℤ) (n : ℕ) :
    ∃ H : ℤ, P.eval B = (∑ i ∈ P.support, if i < n then P.coeff i * B^i else 0)
      + (P.coeff n + B * H) * B^n := by
  refine ⟨∑ i ∈ P.support, if n < i then P.coeff i * B^(i-(n+1)) else 0, ?_⟩
  have mid : P.coeff n = ∑ i ∈ P.support, if i = n then P.coeff i else 0 := by
    rw [sum_ite_eq']
    split
    · rfl
    next h => exact not_ne_iff.mp (mt mem_support_iff.mpr h)
  rw [eval_eq_sum, sum_def, mid, Finset.mul_sum, ← sum_add_distrib,
      Finset.sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i n with h|h|h
  · simp [h,h.ne,not_lt_of_ge h.le]
  · subst i
    simp
  · rw [if_neg (not_lt_of_ge h.le), if_neg (Ne.symm h.ne), if_pos h]
    calc
      _ = P.coeff i * B^((i-(n+1))+n+1) := by rw [show i-(n+1)+n+1=i by omega]
      _ = _ := by rw [pow_succ, pow_add]; ring

private theorem low_bound (P : ℤ[X]) {B : ℤ} (hB : 2 ≤ B) (n : ℕ) :
    |∑ i ∈ P.support, if i < n+1 then P.coeff i * B^i else 0| ≤
      mass P * B^n := by
  have bp : 1 ≤ B := by omega
  unfold mass
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  split
  next h =>
    rw [abs_mul, abs_of_nonneg (show 0 ≤ B^i by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bp (by omega)) (abs_nonneg _)
  next => rw [abs_zero]; positivity

/-- An exact middle digit in a signed expansion. -/
theorem middle (P : ℤ[X]) {B : ℤ} (hB : 2 ≤ B) {n : ℕ} (hn : 0 < n)
    (small : 2 * mass P < B) :
    P.coeff n % B = ((P.eval B + B^n / 2) / B^n) % B := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨H,eqn⟩ := split_eval P B (n+1)
    let L := ∑ i ∈ P.support, if i < n+1 then P.coeff i * B^i else 0
    have bp : 0 < B := by omega
    have lt : 2 * |L| < B^(n+1) := by
      calc
        _ ≤ 2 * (mass P * B^n) :=
          mul_le_mul_of_nonneg_left (low_bound P hB n) (by norm_num)
        _ = (2 * mass P) * B^n := by ring
        _ < B * B^n := mul_lt_mul_of_pos_right small (by positivity)
        _ = _ := by rw [pow_succ, mul_comm]
    have low : (L + B^(n+1) / 2) / B^(n+1) = 0 := by
      have p := le_abs_self L
      have q := neg_le_abs L
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [eqn, add_right_comm, Int.add_mul_ediv_right _ _ (by positivity : B^(n+1) ≠ 0),
      low, zero_add, Int.add_mul_emod_self_left]

theorem coeff_mod (P : ℤ[X]) {B : ℤ} (hB : 2 ≤ B) {n : ℕ} (hn : 0 < n)
    (small : mass P < B / 2) :
    P.coeff n % B = ((P.eval B + B^n / 2) / B^n) % B :=
  middle P hB hn (by omega)

theorem coeff_eq (P : ℤ[X]) {B : ℤ} (hB : 2 ≤ B) {n : ℕ} (hn : 0 < n)
    (small : mass P < B / 2) (hnn : 0 ≤ P.coeff n) :
    P.coeff n = ((P.eval B + B^n / 2) / B^n) % B := by
  have ub := (le_abs_self _).trans (coeff_le_mass P n)
  rw [← coeff_mod P hB hn small, Int.emod_eq_of_lt hnn (by omega)]

theorem mass_support (P : ℤ[X]) (s : Finset ℕ) :
    ∑ i ∈ s, |P.coeff i| ≤ mass P := by
  calc
    _ = ∑ i ∈ s ∩ P.support, |P.coeff i| := by
      symm
      apply Finset.sum_subset inter_subset_left
      intro i hi hi'
      have h : i ∉ P.support := fun h' => hi' (mem_inter.mpr ⟨hi,h'⟩)
      simp [not_ne_iff.mp (mt mem_support_iff.mpr h)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)

theorem mass_sum {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) :
    mass (∑ i ∈ s, P i) ≤ ∑ i ∈ s, mass (P i) := by
  let U := (∑ i ∈ s, P i).support
  calc
    _ ≤ ∑ j ∈ U, ∑ i ∈ s, |(P i).coeff j| := by
      apply sum_le_sum
      intro j _
      rw [Polynomial.finsetSum_coeff]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ j ∈ U, |(P i).coeff j| := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => mass_support (P i) U

theorem mass_monomial (n : ℕ) (a : ℤ) : mass (monomial n a) = |a| := by
  by_cases h : a = 0
  · simp [mass,h]
  simp [mass,support_monomial n h]

theorem mass_mul (P Q : ℤ[X]) : mass (P * Q) ≤ mass P * mass Q := by
  have split (R : ℤ[X]) : ∑ j ∈ R.support, monomial j (R.coeff j) = R := by
    simpa only [sum_def] using sum_monomial_eq R
  calc
    _ = mass (∑ i ∈ P.support, ∑ j ∈ Q.support,
        monomial i (P.coeff i) * monomial j (Q.coeff j)) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, split]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
        mass (monomial i (P.coeff i) * monomial j (Q.coeff j)) :=
      (mass_sum _ _).trans (sum_le_sum fun _ _ => mass_sum _ _)
    _ = _ := by
      simp only [monomial_mul_monomial, mass_monomial, abs_mul]
      rw [mass, mass, Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem mass_reflect (n : ℕ) (P : ℤ[X]) : mass (reflect n P) = mass P := by
  unfold mass
  rw [reflect_support, Finset.sum_image (revAt n).injective.injOn]
  simp only [coeff_reflect, revAt_invol]

theorem coeff_mul_reflect (n : ℕ) (P : ℤ[X]) :
    (P * reflect n P).coeff n = ∑ j ∈ range (n+1), (P.coeff j)^2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * (reflect n P).coeff j) n]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_reflect, revAt_le (Nat.sub_le n i), Nat.sub_sub_self h, sq]

/-- Simultaneous recovery by one integer remainder. Terms above degree n,
if present, do not contribute to the middle coefficient. -/
theorem squares {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) {n : ℕ} (hn : 0 < n)
    {B : ℤ} (hB : 2 ≤ B) (hs : (∑ i ∈ s, (mass (P i))^2) < B / 2) :
    (∑ i ∈ s, ∑ j ∈ range (n+1), ((P i).coeff j)^2) =
      (((∑ i ∈ s, (P i).eval B * (reflect n (P i)).eval B) + B^n / 2) / B^n) % B := by
  let T := ∑ i ∈ s, P i * reflect n (P i)
  have ht : mass T < B / 2 := by
    refine lt_of_le_of_lt ((mass_sum s _).trans (sum_le_sum ?_)) hs
    intro i _
    exact (mass_mul _ _).trans (by rw [mass_reflect, sq])
  have hc : T.coeff n = ∑ i ∈ s, ∑ j ∈ range (n+1), ((P i).coeff j)^2 := by
    simp only [T, Polynomial.finsetSum_coeff, coeff_mul_reflect]
  have he : T.eval B = ∑ i ∈ s, (P i).eval B * (reflect n (P i)).eval B := by
    simp only [T, Polynomial.eval_finsetSum, eval_mul]
  rw [← hc, ← he]
  apply coeff_eq T hB hn ht
  rw [hc]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem eval_reflect (P : ℤ[X]) {n : ℕ} (hn : P.natDegree ≤ n) (B : ℤ) :
    (reflect n P).eval B = ∑ j ∈ P.support, P.coeff j * B^(n-j) := by
  rw [eval_eq_sum, sum_def, reflect_support, Finset.sum_image (revAt n).injective.injOn]
  apply sum_congr rfl
  intro j h
  rw [coeff_reflect, revAt_invol, revAt_le ((le_natDegree_of_mem_supp j h).trans hn)]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- Specialization to the common width of the state and variation checks. -/
theorem eight_squares {ι : Type*} (s : Finset ι) (P : ι → ℤ[X])
    (hcard : s.card ≤ 8) (hm : ∀ i ∈ s, mass (P i) ≤ 2^411) :
    (∑ i ∈ s, ∑ j ∈ range 169, ((P i).coeff j)^2) =
      (((∑ i ∈ s, (P i).eval (2^832) * (reflect 168 (P i)).eval (2^832)) +
        (2^832)^168 / 2) / (2^832)^168) % (2^832) := by
  apply squares (n := 168) s P (by decide) (by norm_num)
  calc
    _ ≤ ∑ _i ∈ s, ((2:ℤ)^411)^2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (mass_nonneg (P i)) (hm i hi) 2
    _ = (s.card:ℤ) * ((2:ℤ)^411)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 8 * ((2:ℤ)^411)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ < _ := by norm_num

end LengthGrowth.RotatingFront.Short.Middle

#print axioms LengthGrowth.RotatingFront.Short.Middle.coeff_mod
#print axioms LengthGrowth.RotatingFront.Short.Middle.coeff_eq
#print axioms LengthGrowth.RotatingFront.Short.Middle.squares
#print axioms LengthGrowth.RotatingFront.Short.Middle.eight_squares
