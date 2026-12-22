import Migration.Carrier.LongPeriod.FoldingIndex

/-! # Absolute convergence of the sum of all contributions at the same physical frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}

def fold (N r : ℤ) (x : ℤ → ℤ → E) (q : ℤ) :=
  ∑' l, x (slow N r q l) l

theorem fold_abs (N r : ℤ) (s : Mixed wt k wt j x) :
    Summable (fun t : ℤ × ℤ => ‖x (slow N r t.1 t.2) t.2‖) :=
  (reindex N r).symm.summable_iff.mpr (s.absolute wt_one wt_one)

theorem fold_sum [CompleteSpace E] (N r : ℤ) (s : Mixed wt k wt j x) (q : ℤ) :
    HasSum (fun l => x (slow N r q l) l) (fold N r x q) :=
  ((fold_abs N r s).prod_factor q).of_norm.hasSum

theorem weighted_sum (s : Mixed wt k wt j x) :
    HasSum (fun t : ℤ × ℤ => wt t.1 ^ k * (wt t.2 ^ j * ‖x t.1 t.2‖))
      (mixedNorm wt k wt j x) := by
  have u := (mixed_iff wt_pos wt_pos).mp s
  have v := u.hasSum
  rw [u.tsum_prod] at v
  simpa only [mixedNorm,orderNorm,tsum_mul_left] using v

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.fold_abs
#print axioms MigrationGeometry.Carrier.LongPeriod.fold_sum
#print axioms MigrationGeometry.Carrier.LongPeriod.weighted_sum
