import Migration.Carrier.LongPeriod.VariationKernel

/-! # Bound variable phase shifts while retaining only three powers of the fast frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {z w ξ τ : ℝ}

theorem shifted_weight (p : |ξ| ≤ 1) (τ : ℝ) (l : ℤ) :
    |(l:ℝ)+(ξ+τ)| ≤ (1+|τ|)*wt l := by
  have h := abs_add_le (l:ℝ) ξ
  have w := abs_add_le ((l:ℝ)+ξ) τ
  unfold wt
  rw [← add_assoc]
  nlinarith only [h,w,p,mul_nonneg (abs_nonneg τ) (abs_nonneg (l:ℝ))]

theorem phase_weight (p : |ξ| ≤ 1) (τ : ℝ) (l t : ℤ) :
    ‖row (l+(ξ+τ)) t - row (l+ξ) t‖ ≤
      changeCost τ * shiftKernel t * wt (l-t)^3 := by
  let R := (1+|τ|) * wt t * wt (l-t)
  have d := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (abs_nonneg τ) : (1:ℝ) ≤ 1+|τ|) (wt_one t)
  have b : 1 ≤ R := one_le_mul_of_one_le_of_one_le d (wt_one _)
  have u : (1+|τ|)*wt l ≤ R := by
    unfold R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using wt_add t (l-t)) (by positivity)
  have v : |(l:ℝ)+ξ| ≤ R := by
    apply le_trans _ u
    exact (by simpa using shifted_weight p 0 l : |(l:ℝ)+ξ| ≤ wt l).trans
      (le_mul_of_one_le_left (wt_pos _).le (le_add_of_nonneg_right (abs_nonneg _)))
  have e : |l+(ξ+τ)-(t:ℝ)| ≤ R := by
    rw [show (l:ℝ)+(ξ+τ)-t = ((l-t:ℤ):ℝ)+(ξ+τ) by push_cast; ring]
    apply (shifted_weight p τ _).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (wt_one t))
      (wt_pos _).le
  apply (local_variation _ _ _ b ((shifted_weight p τ l).trans u) v e).trans_eq
  rw [show (l:ℝ)+(ξ+τ)-(l+ξ) = τ by ring]
  unfold R changeCost shiftKernel
  ring

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.shifted_weight
#print axioms MigrationGeometry.Carrier.LongPeriod.phase_weight
