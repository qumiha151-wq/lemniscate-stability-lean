import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fourth-order residual of a modulated trigonometric corrector.
Both undifferentiated amplitudes cancel exactly. -/

noncomputable section

namespace LengthGrowth.RotatingFront.Corrector

def wave (a b : ℝ → ℝ) (y : ℝ) : ℝ := a y * Real.cos y + b y * Real.sin y

def residual (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  iteratedDeriv 4 w y + 5 / 2 * iteratedDeriv 2 w y + 3 / 2 * w y

variable {a b : ℝ → ℝ}

theorem wave_derivative {n : ℕ} {y : ℝ}
    (ha : ContDiffAt ℝ n a y) (hb : ContDiffAt ℝ n b y) :
    iteratedDeriv n (wave a b) y =
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i a y *
        iteratedDeriv (n - i) Real.cos y) +
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i b y *
        iteratedDeriv (n - i) Real.sin y) := by
  have hc : ContDiffAt ℝ n Real.cos y := Real.contDiff_cos.contDiffAt
  have hs : ContDiffAt ℝ n Real.sin y := Real.contDiff_sin.contDiffAt
  exact (iteratedDeriv_add (ha.mul hc) (hb.mul hs)).trans
    (congrArg₂ (· + ·) (iteratedDeriv_mul ha hc) (iteratedDeriv_mul hb hs))

theorem wave_residual_at {y : ℝ} (ha : ContDiffAt ℝ 4 a y) (hb : ContDiffAt ℝ 4 b y) :
    residual (wave a b) y =
      (iteratedDeriv 4 a y + 4 * iteratedDeriv 3 b y - 7 / 2 * iteratedDeriv 2 a y +
        iteratedDeriv 1 b y) * Real.cos y +
      (iteratedDeriv 4 b y - 4 * iteratedDeriv 3 a y - 7 / 2 * iteratedDeriv 2 b y -
        iteratedDeriv 1 a y) * Real.sin y := by
  have ha₂ : ContDiffAt ℝ 2 a y := ha.of_le (by norm_num)
  have hb₂ : ContDiffAt ℝ 2 b y := hb.of_le (by norm_num)
  rw [residual, wave_derivative (n := 4) ha hb, wave_derivative (n := 2) ha₂ hb₂, wave]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

theorem wave_residual (ha : ContDiff ℝ 4 a) (hb : ContDiff ℝ 4 b) (y : ℝ) :
    residual (wave a b) y =
      (iteratedDeriv 4 a y + 4 * iteratedDeriv 3 b y - 7 / 2 * iteratedDeriv 2 a y +
        iteratedDeriv 1 b y) * Real.cos y +
      (iteratedDeriv 4 b y - 4 * iteratedDeriv 3 a y - 7 / 2 * iteratedDeriv 2 b y -
        iteratedDeriv 1 a y) * Real.sin y :=
  wave_residual_at ha.contDiffAt hb.contDiffAt

theorem wave_residual_bound_at {y B : ℝ} (ha : ContDiffAt ℝ 4 a y)
    (hb : ContDiffAt ℝ 4 b y)
    (hA : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n a y| ≤ B)
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n b y| ≤ B) :
    |residual (wave a b) y| ≤ 19 * B := by
  have hc : |iteratedDeriv 4 a y + 4 * iteratedDeriv 3 b y -
      7 / 2 * iteratedDeriv 2 a y + iteratedDeriv 1 b y| ≤ 19 / 2 * B := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hA 4 (by decide) le_rfl),
      abs_le.mp (hB 3 (by decide) (by decide)), abs_le.mp (hA 2 (by decide) (by decide)),
      abs_le.mp (hB 1 le_rfl (by decide))]
  have hs : |iteratedDeriv 4 b y - 4 * iteratedDeriv 3 a y -
      7 / 2 * iteratedDeriv 2 b y - iteratedDeriv 1 a y| ≤ 19 / 2 * B := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hB 4 (by decide) le_rfl),
      abs_le.mp (hA 3 (by decide) (by decide)), abs_le.mp (hB 2 (by decide) (by decide)),
      abs_le.mp (hA 1 le_rfl (by decide))]
  rw [wave_residual_at ha hb]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have hc' := (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)).trans hc
  have hs' := (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans hs
  exact (add_le_add hc' hs').trans (le_of_eq (by ring))

theorem wave_residual_bound (ha : ContDiff ℝ 4 a) (hb : ContDiff ℝ 4 b) {y B : ℝ}
    (hA : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n a y| ≤ B)
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n b y| ≤ B) :
    |residual (wave a b) y| ≤ 19 * B :=
  wave_residual_bound_at ha.contDiffAt hb.contDiffAt hA hB

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.wave_residual
#print axioms LengthGrowth.RotatingFront.Corrector.wave_residual_bound

