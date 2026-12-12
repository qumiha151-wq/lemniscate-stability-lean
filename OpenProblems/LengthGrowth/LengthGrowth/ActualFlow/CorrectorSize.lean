import LengthGrowth.ActualFlow.CorrectorResidual
import Mathlib.Data.Nat.Choose.Sum

/-! Bounds on all derivatives through order four of a modulated wave. -/

namespace LengthGrowth.RotatingFront.Corrector

variable {a b : ℝ → ℝ}

private theorem component_size {y B : ℝ} (hA : ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n a y| ≤ B)
    {c : ℝ → ℝ} (hc : ∀ j, |iteratedDeriv j c y| ≤ 1) (n : ℕ) (hn : n ≤ 4) :
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i a y *
      iteratedDeriv (n - i) c y| ≤ 16 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hA 0 (by decide))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 4 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (hc (n - i))).trans
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hA i hi') (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ n * B := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    _ ≤ 16 * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans (by norm_num)

/-- Pointwise C⁴ hypotheses suffice. The factor is twice the largest
binomial sum among the five possible orders. -/
theorem wave_size_at {y B : ℝ} (ha : ContDiffAt ℝ 4 a y) (hb : ContDiffAt ℝ 4 b y)
    (hA : ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n a y| ≤ B)
    (hB : ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n b y| ≤ B) (n : ℕ) (hn : n ≤ 4) :
    |iteratedDeriv n (wave a b) y| ≤ 32 * B := by
  have ha' : ContDiffAt ℝ n a y := ha.of_le (by exact_mod_cast hn)
  have hb' : ContDiffAt ℝ n b y := hb.of_le (by exact_mod_cast hn)
  rw [wave_derivative ha' hb']
  apply (abs_add_le _ _).trans
  apply (add_le_add (component_size hA (fun j => Real.abs_iteratedDeriv_cos_le_one j y) n hn)
    (component_size hB (fun j => Real.abs_iteratedDeriv_sin_le_one j y) n hn)).trans
  exact le_of_eq (by ring)

theorem wave_size (ha : ContDiff ℝ 4 a) (hb : ContDiff ℝ 4 b) {y B : ℝ}
    (hA : ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n a y| ≤ B)
    (hB : ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n b y| ≤ B) (n : ℕ) (hn : n ≤ 4) :
    |iteratedDeriv n (wave a b) y| ≤ 32 * B :=
  wave_size_at ha.contDiffAt hb.contDiffAt hA hB n hn

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.wave_size

