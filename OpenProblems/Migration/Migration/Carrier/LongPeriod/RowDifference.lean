import Migration.Carrier.LongPeriod.FourthDifference

/-! # Only the fourth derivative and the divergence term change under a phase shift -/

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
variable {R : ℝ}

def atom (t : ℤ) : ℝ := if t = 0 then 1 else 0

def variation (t : ℤ) : ℝ := 4*atom t + 2*‖cf 0 jacV t‖

theorem row_diff (z w : ℝ) (t : ℤ) :
    ‖row z t - row w t‖ ≤ |z^4-w^4| * atom t +
      |z*(z-t)-w*(w-t)| * ‖cf 0 jacV t‖ := by
  have h : row z t - row w t =
      (((z^4-w^4)*atom t:ℝ):ℂ) -
        ((z*(z-t)-w*(w-t):ℝ):ℂ) * cf 0 jacV t := by
    rw [row_explicit,row_explicit,atom]
    split <;> push_cast <;> ring
  have u : 0 ≤ atom t := by unfold atom; split <;> norm_num
  rw [h]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg u]

theorem local_variation (z w : ℝ) (t : ℤ) (b : 1 ≤ R)
    (u : |z| ≤ R) (v : |w| ≤ R) (e : |z-t| ≤ R) :
    ‖row z t - row w t‖ ≤ |z-w| * R^3 * variation t := by
  have l : 0 ≤ atom t := by unfold atom; split <;> norm_num
  have d : R ≤ R^3 := by simpa using pow_le_pow_right₀ b (show 1 ≤ (3:ℕ) by decide)
  apply (row_diff z w t).trans
  have a := (quadratic_difference z w t v e).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg _))
  apply (add_le_add (mul_le_mul_of_nonneg_right (fourth_difference z w u v) l)
    (mul_le_mul_of_nonneg_right a (norm_nonneg (cf 0 jacV t)))).trans_eq
  unfold variation
  ring

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.row_diff
#print axioms MigrationGeometry.Carrier.LongPeriod.local_variation
