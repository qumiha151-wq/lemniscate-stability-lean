module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Two finite convolution bounds for the positive resonance recursion.
The hypotheses use only the lower bound on dₖ Bₖ, the differentiated
recursion at a single degree and the pointwise relation a Pₖ² ≤ Hₖ Bₖ. -/
public noncomputable section
open Finset
namespace FiveQuestions.Quadratic

def conv (h : ℕ) (H F : ℕ → ℝ) :=
  ∑ k ∈ Ico 1 h, F k * H (h-k)

def moment (h : ℕ) (H F : ℕ → ℝ) :=
  ∑ k ∈ Ico 1 h, (k:ℝ) * F k * H (h-k)

theorem reflected (h : ℕ) (H : ℕ → ℝ) :
    (h:ℝ) * conv h H H = 2 * moment h H H := by
  let f := fun k : ℕ => (k:ℝ) * H k * H (h-k)
  have hr := sum_Ico_reflect f 1 (m := h) (n := h) (Nat.le_succ h)
  rw [show h + 1 - h = 1 by omega, Nat.add_sub_cancel] at hr
  change (h:ℝ) * conv h H H = 2 * ∑ k ∈ Ico 1 h, f k
  rw [two_mul]
  conv_rhs => rhs; rw [← hr]
  unfold conv
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have kl := (mem_Ico.mp hk).2.le
  dsimp [f]
  rw [Nat.sub_sub_self kl, Nat.cast_sub kl]
  ring

theorem positive_product {h : ℕ} (hp : 0 < h) (H B : ℕ → ℝ) {a : ℝ}
    (hH : ∀ i, 0 ≤ H i)
    (hd : ∀ k ∈ Ico 1 h, a * H k ≤ 4 * B k)
    (he : moment h H B = ((h:ℝ)-1)*H h) :
    a * conv h H H ≤ 8 * H h := by
  have hk : a * moment h H H ≤ 4 * moment h H B := by
    unfold moment
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k hmem
    have hc := mul_le_mul_of_nonneg_left (hd k hmem)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hH (h-k)))
    linarith only [hc]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by positivity)
  rw [he] at hk
  linarith only [hk, hH h, congrArg (a * ·) (reflected h H)]

theorem action_product {h : ℕ} (H B : ℕ → ℝ)
    (hH : ∀ i, 0 ≤ H i) (hB : ∀ i ∈ Ico 1 h, 0 ≤ B i)
    (he : moment h H B = ((h:ℝ)-1)*H h) :
    conv h H B ≤ ((h:ℝ)-1)*H h := by
  rw [← he]
  unfold conv moment
  apply sum_le_sum
  intro k hk
  have hl : (1:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hB k hk) hl) (hH _)

/-- The square-root gain required for n times epsilon small. -/
theorem mixed_product {h : ℕ} (hp : 0 < h) (H B P : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hH : ∀ i, 0 ≤ H i) (hB : ∀ i ∈ Ico 1 h, 0 ≤ B i)
    (hd : ∀ k ∈ Ico 1 h, a * H k ≤ 4 * B k)
    (hP : ∀ k ∈ Ico 1 h, a * (P k)^2 ≤ H k * B k)
    (he : moment h H B = ((h:ℝ)-1)*H h) :
    (a * conv h H P)^2 ≤ 8 * ((h:ℝ)-1) * (H h)^2 := by
  have hu : (a * conv h H P)^2 ≤ (a * conv h H H) * conv h H B := by
    unfold conv
    rw [mul_sum]
    conv_rhs => lhs; rw [mul_sum]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun k _ => mul_nonneg ha (mul_nonneg (hH _) (hH _))
    · exact fun k hk => mul_nonneg (hB k hk) (hH _)
    intro k hk
    have hv := mul_le_mul_of_nonneg_left (hP k hk) (mul_nonneg ha (sq_nonneg (H (h-k))))
    linarith only [hv]
  have hn : 0 ≤ conv h H B := sum_nonneg fun k hk => mul_nonneg (hB k hk) (hH _)
  refine hu.trans ((mul_le_mul (positive_product hp H B hH hd he)
    (action_product H B hH hB he) hn (mul_nonneg (by positivity) (hH _))).trans ?_)
  exact le_of_eq (by ring)

theorem quadratic_scale {M N m n q P : ℝ} (hm : 0 < m) (hp : 0 < P)
    (hq : 0 < q) (hM : M = q*m) (hN : 2*N = q*n) :
    n*(n/(m*P)) = 4*N^2/(P*M*q) := by
  rw [hM,show 4*N^2 = (q*n)^2 by rw [← hN]; ring]
  field_simp

#print axioms reflected
#print axioms positive_product
#print axioms action_product
#print axioms mixed_product
#print axioms quadratic_scale
end FiveQuestions.Quadratic
