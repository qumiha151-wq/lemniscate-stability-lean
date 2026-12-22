import Migration.Carrier.LongPeriod.MovedCell

/-! # The exact physical row is the restriction of the cell row with translated phase -/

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
variable [NormedSpace ℂ E] [CompleteSpace E]

theorem summand_slow (N r q t : ℤ) (s : Mixed wt k wt j x) :
    HasSum (fun l => summand N r q x l t)
      (row (waveNo N q) t • fold N r x (q-N*t)) := by
  have b := ((Equiv.subRight t).hasSum_iff.mpr (fold_sum N r s (q-N*t))).const_smul
    (row (waveNo N q) t)
  apply b.congr_fun
  intro l
  change summand N r q x l t =
    row (waveNo N q) t • x (slow N r (q-N*t) (l-t)) (l-t)
  rw [summand,slow_step]

theorem physical_sum (p : 0 < N) (r q : ℤ) (s : Mixed wt k wt j x) :
    HasSum (fun t => row (waveNo N q) t • fold N r x (q-N*t)) (fold N r (moved N r x) q) := by
  have v := summand_sum p r q s
  have d := v.hasSum.prod_fiberwise (fun l => summand_fast p r q l s)
  exact swap_series v (fun l => summand_fast p r q l s) (summand_slow N r q · s)
    d.summable.hasSum

theorem physical_eq (p : 0 < N) (r : ℤ) (s : Mixed wt k wt j x) :
    physical N (fold N r x) = fold N r (moved N r x) :=
  funext fun q => (physical_sum p r q s).tsum_eq

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.summand_slow
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_sum
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_eq
