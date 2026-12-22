import Migration.Carrier.Frequency.LowerColumn

/-! # A summable majorant independent of the positive shift -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

def invDiag (ξ L : ℝ) (n : ℤ) := (L + freq ξ n ^ 4)⁻¹
def weightLoss (ξ L : ℝ) (n : ℤ) := invDiag ξ L n * (1+freq ξ n)^2

theorem invDiag_pos (l : 1 ≤ L) (ξ : ℝ) (n : ℤ) : 0 < invDiag ξ L n := by
  unfold invDiag
  positivity

theorem diag_loss (l : 1 ≤ L) (ξ : ℝ) (n : ℤ) : invDiag ξ L n ≤ weightLoss ξ L n :=
  le_mul_of_one_le_right (invDiag_pos l ξ n).le
    (one_le_pow₀ (le_add_of_nonneg_right (freq_nn _ _)))

theorem wt_freq (h : |ξ| ≤ 1) (n : ℤ) : wt n ≤ 2*(1+freq ξ n) := by
  have a : |(n:ℝ)| - freq ξ n ≤ 1 := by
    apply (le_abs_self _).trans
    apply (abs_abs_sub_abs_le_abs_sub ..).trans
    simpa using h
  unfold wt
  linarith [freq_nn ξ n]

theorem fourth_add_one (x : ℝ) : (1+x)^4 ≤ 8*(1+x^4) := by
  have h : (1+x)^2 ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (1-x)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (1-x^2)]

theorem loss_bound (h : |ξ| ≤ 1) (l : 1 ≤ L) (n : ℤ) :
    weightLoss ξ L n ≤ 32 * kernel n := by
  have v := freq_nn ξ n
  rw [weightLoss,invDiag,kernel,← div_eq_mul_one_div,
    le_div_iff₀ (sq_pos_of_pos (wt_pos _)),mul_assoc,inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ (1+freq ξ n)^2 * (2*(1+freq ξ n))^2 := by gcongr; exacts [(wt_pos _).le,wt_freq h n]
    _ = 4*(1+freq ξ n)^4 := by ring
    _ ≤ _ := by linarith only [fourth_add_one (freq ξ n),l]

theorem loss_sum (h : |ξ| ≤ 1) (l : 1 ≤ L) : Summable (weightLoss ξ L) :=
  (kernel_sum.mul_left 32).of_nonneg_of_le
    (fun n => (invDiag_pos l ξ n).le.trans (diag_loss l ξ n)) (loss_bound h l)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.loss_bound
#print axioms MigrationGeometry.Carrier.Frequency.loss_sum
