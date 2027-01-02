module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Bounds for the two tails at logarithmic turning scale. -/
public noncomputable section
open Finset Filter Topology
namespace FiveQuestions.Scale

/-- Logarithmic version of a chain of overlapping disks, with loss M. -/
theorem disk_chain (x : ℕ → ℝ) (M : ℝ)
    (hs : ∀ j, 2*x j-M ≤ x (j+1)) (j : ℕ) :
    M-x j ≤ 2^j*(M-x 0) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; linarith only [ih,hs j]

/-- Subtract the two-axis correction. The series is unnormalized. -/
theorem shift_tail (f : ℝ → ℝ) (r u : ℝ)
    (hs : Summable (fun i : ℕ => f (r^i*u))) :
    (∑' i : ℕ, f (r^i*u)) = f u + ∑' i : ℕ, f (r^i*(r*u)) := by
  rw [hs.tsum_eq_zero_add]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem neutral_correction (f : ℝ → ℝ) (r u : ℝ) (hr : 0 < r)
    (hs : Summable (fun i : ℕ => f (r^i*u))) :
    let Q := fun t => -(∑' i : ℕ, f (r^i*t)) / r
    f u + r*(Q u-Q (r*u)) = 0 := by
  intro Q
  dsimp [Q]
  rw [shift_tail f r u hs]
  field_simp
  ring_nf

/-- When two decaying coordinates overlap, the neutral displacement
of a wait with n+1 steps costs the square of r^n. -/
theorem neutral_wait (u v z E : ℕ → ℝ) {a b r C : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hu : ∀ i, i ≤ n → |u (i+1)| ≤ a*r^(n-i))
    (hv : ∀ i, i ≤ n → |v i| ≤ b*r^i)
    (he : ∀ i, i ≤ n → |E i| ≤ C)
    (hz : ∀ i, i ≤ n → z (i+1) = z i + (u (i+1))^2 * (v i)^2 * E i) :
    |z (n+1)-z 0| ≤ ((n:ℝ)+1)*(a*b*r^n)^2*C := by
  have hd : ∀ i ∈ range (n+1), |z (i+1)-z i| ≤ (a*b*r^n)^2*C := by
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have ht := mul_le_mul (hu i hi') (hv i hi') (abs_nonneg _) (by positivity)
    rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hi'] at ht
    rw [hz i hi',add_sub_cancel_left,← mul_pow,abs_mul,abs_pow,abs_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2) (he i hi')
      (abs_nonneg _) (sq_nonneg _)
  rw [← sum_range_sub z (n+1)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

/-- No repeated product of inverse angles in the neutral recurrence. -/
theorem neutral_chain (x a b c : ℕ → ℝ) (L R : ℝ)
    (hL : 0 ≤ L) (ha : ∀ i, |a i| ≤ L) (hb : ∀ i, |b i| ≤ R)
    (hc : ∀ i, |c i| ≤ R)
    (hx : ∀ i, x (i+1) = x i + a i*b i + c i) (n : ℕ) :
    |x n-x 0| ≤ n*(L*R+R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n,show x n+a n*b n+c n-x 0=(x n-x 0)+(a n*b n+c n) by ring,
      Nat.cast_add,Nat.cast_one]
    have ht := mul_le_mul (ha n) (hb n) (abs_nonneg _) hL
    rw [← abs_mul] at ht
    exact (abs_add_le _ _).trans ((add_le_add ih
      ((abs_add_le _ _).trans (add_le_add ht (hc n)))).trans (le_of_eq (by ring)))

theorem response_choice (x y : ℝ) :
    |x|/2 ≤ |4*x+y| ∨ |x|/2 ≤ |5*x+y| := by
  by_contra! h
  have ht := abs_sub (5*x+y) (4*x+y)
  rw [show 5*x+y-(4*x+y)=x by ring] at ht
  linarith only [ht,h.1,h.2]

theorem leading_term (a b x y m L l : ℝ) :
    L*(a*(b*m*y)-(a*m*x)*b)+l*(b*(a*m*x)-(b*m*y)*a) =
      (L-l)*(a*b*m*(y-x)) := by ring

theorem angle_integer (D j p : ℕ) : (D*2^p).Coprime (2*D*j+1) := by
  have hd : (2*D*j+1).Coprime (2*D) := by rw [Nat.coprime_mul_left_add_left]; simp
  have ht := Nat.coprime_mul_iff_left.mp hd.symm
  exact Nat.coprime_mul_iff_left.mpr ⟨ht.2,ht.1.pow_left p⟩

theorem half_period {α : Type*} (a : ℕ → α) (d : ℕ)
    (hp : ∀ j, a (j+d) = a j) (n : ℕ) (hd : d ∣ n) (j : ℕ) :
    a (j+n) = a j := by
  obtain ⟨k,rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]

theorem primitive_word {α : Type*} (a : ℕ → α) (p d : ℕ)
    (hchange : a (2^p) ≠ a 0) (hd : d ∣ 2^(p+1))
    (hp : ∀ j, a (j+d) = a j) : d = 2^(p+1) := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rcases lt_or_eq_of_le hi with hl|hl
  · have hv : d ∣ 2^p := by rw [he]; exact pow_dvd_pow 2 (Nat.le_of_lt_succ hl)
    exact (hchange (by simpa using half_period a d hp _ hv 0)).elim
  · rw [he,hl]

theorem balanced (e : ℕ → ℤ) (w : ℕ) (hf : ∀ i < w, e (w+i) = -e i) :
    ∑ i ∈ range (2*w), e i = 0 := by
  rw [two_mul,sum_range_add]
  have he : (∑ i ∈ range w, e (w+i)) = ∑ i ∈ range w, -e i :=
    sum_congr rfl fun i hi => hf i (mem_range.mp hi)
  rw [he,sum_neg_distrib,add_neg_cancel]

#print axioms disk_chain
#print axioms shift_tail
#print axioms neutral_correction
#print axioms neutral_wait
#print axioms neutral_chain
#print axioms response_choice
#print axioms leading_term
#print axioms angle_integer
#print axioms half_period
#print axioms primitive_word
#print axioms balanced
end FiveQuestions.Scale
