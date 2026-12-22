import Migration.Carrier.LongPeriod.PhysicalInterchange

/-! # Factored difference bounds for the leading and divergence symbols -/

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

theorem square_difference (z w : ℝ) (u : |z| ≤ R) (v : |w| ≤ R) :
    |z^2-w^2| ≤ |z-w| * (2*R) := by
  rw [sq_sub_sq,abs_mul,mul_comm |z+w|]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
    ((add_le_add u v).trans_eq (two_mul R).symm)) (abs_nonneg _)

theorem fourth_difference (z w : ℝ) (u : |z| ≤ R) (v : |w| ≤ R) :
    |z^4-w^4| ≤ |z-w| * (4*R^3) := by
  have a : |z^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) u _
  have b : |w^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) v _
  have l := (square_difference _ _ a b).trans
    (mul_le_mul_of_nonneg_right (square_difference _ _ u v) (by positivity))
  rw [← pow_mul,← pow_mul] at l
  exact l.trans_eq (by ring)

theorem quadratic_difference (z w t : ℝ) (u : |w| ≤ R) (v : |z-t| ≤ R) :
    |z*(z-t)-w*(w-t)| ≤ |z-w| * (2*R) := by
  rw [show z*(z-t)-w*(w-t) = (z-w)*((z-t)+w) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
    ((add_le_add v u).trans_eq (two_mul R).symm)) (abs_nonneg _)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.fourth_difference
#print axioms MigrationGeometry.Carrier.LongPeriod.quadratic_difference
