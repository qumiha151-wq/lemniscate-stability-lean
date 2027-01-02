module

public import Passage
import all Passage

/-! Orthogonal scale bounds used in the half-unit criterion. -/
public noncomputable section
open Finset
namespace FiveQuestions.Scales

def potential (x : ℝ) := 1/(1+x^2)

theorem multiplier {t m : ℝ} (a : m^2 ≤ 4*t^2) (b : m^2*t^2 ≤ 4) :
    m^2 ≤ 14*(potential t - potential (2*t)) := by
  have h : m^2*(1+t^2)*(1+(2*t)^2) ≤ 42*t^2 := by
    have he : m^2 ≤ 4 := by
      by_cases ht : t^2 ≤ 1
      · linarith
      · linarith only [b,mul_le_mul_of_nonneg_left (le_of_not_ge ht) (sq_nonneg m)]
    linarith only [a,mul_le_mul_of_nonneg_right b (sq_nonneg t),
      mul_le_mul_of_nonneg_right he (sq_nonneg t),sq_nonneg t]
  unfold potential
  field_simp
  linarith only [h]

theorem dyadic (m : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (ha : ∀ i < n, m i^2 ≤ 4*(2^i*t)^2)
    (hb : ∀ i < n, m i^2*(2^i*t)^2 ≤ 4) :
    (∑ i ∈ range n, m i^2) ≤ 14*(potential t - potential (2^n*t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ (2:ℝ) n, mul_right_comm (2^n : ℝ) 2 t,
      mul_comm ((2:ℝ)^n*t) 2]
    linarith only [ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)),
      multiplier (ha n (by omega)) (hb n (by omega))]

theorem square_sum (m : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (ha : ∀ i < n, m i^2 ≤ 4*(2^i*t)^2)
    (hb : ∀ i < n, m i^2*(2^i*t)^2 ≤ 4) :
    (∑ i ∈ range n, m i^2) ≤ 14 := by
  have h : potential t ≤ 1 := by
    unfold potential
    field_simp
    linarith only [sq_nonneg t]
  have g : 0 ≤ potential (2^n*t) := by unfold potential; positivity
  linarith only [dyadic m t n ha hb,h,g]

theorem modes {ι : Type*} (J : Finset ι) (m : ι → ℕ → ℝ) (t P : ι → ℝ) (n : ℕ)
    (hp : ∀ j ∈ J, 0 ≤ P j)
    (ha : ∀ j ∈ J, ∀ i < n, m j i^2 ≤ 4*(2^i*t j)^2)
    (hb : ∀ j ∈ J, ∀ i < n, m j i^2*(2^i*t j)^2 ≤ 4) :
    ∑ i ∈ range n, ∑ j ∈ J, (m j i)^2*P j ≤ 14*∑ j ∈ J, P j := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (square_sum _ _ _ (ha j hj) (hb j hj)) (hp j hj)

theorem narrow_reversal {u : ℝ} (hu : -(1/2) ≤ u) :
    (u-1)^2 ≤ 9*(|u|-1)^2 := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (u-1)]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith only [mul_nonneg (show 0 ≤ u+1/2 by linarith)
      (show 0 ≤ u+2 by linarith)]

theorem one_sided {u : ℝ} (hu : -(1/2) ≤ u) :
    |u|^3 ≤ u^3+1/4 := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [pow_le_pow_left₀ (show 0 ≤ -u by linarith)
      (show -u ≤ 1/2 by linarith) 3]

theorem sixth_power {K U D : ℝ} (hk : 4 ≤ K)
    (hu : K^2/8 ≤ U) (hd : U^3 ≤ D) :
    K^4*(1+U) ≤ 128*D := by
  have hs : 1 ≤ U := by nlinarith only [hk,hu]
  have hh : K^4 ≤ 64*U^2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ K^2/8 by positivity) hu 2]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ K^4 by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ U by linarith),hd]

theorem many_scales (E : ℕ → ℝ) (n : ℕ) {D A : ℝ}
    (hd : 0 ≤ D) (he : ∑ i ∈ range n, E i^2 ≤ A) :
    (∑ i ∈ range n, E i)^2*D ≤ n*A*D := by
  have h : (∑ i ∈ range n, E i)^2 ≤ n*∑ i ∈ range n, E i^2 := by
    have h₁ : (∑ i ∈ range n, ∑ j ∈ range n, (E i * E j + E i * E j)) ≤
          (∑ i ∈ range n, ∑ j ∈ range n, (E i ^ 2 + E j ^ 2)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      linarith only [sq_nonneg (E i-E j)]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul,
      card_range] at h₁
    linarith only [h₁]
  exact mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left he (by positivity))) hd

#print axioms multiplier
#print axioms dyadic
#print axioms square_sum
#print axioms modes
#print axioms narrow_reversal
#print axioms one_sided
#print axioms sixth_power
#print axioms many_scales
end FiveQuestions.Scales
