import Migration.Carrier.LongPeriod.LinePaths

/-! # Sum differences and complex linear combinations over each collision class -/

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
variable [CompleteSpace E] {y : ℤ → ℤ → E}

theorem line_sub (N r : ℤ) (s : Mixed wt k wt j x) (t : Mixed wt k wt j y) :
    fold N r (x-y) = fold N r x - fold N r y :=
  funext fun q => ((fold_sum N r s q).sub (fold_sum N r t q)).tsum_eq

theorem line_linear [NormedSpace ℂ E] (N r : ℤ) (s : Mixed wt k wt j x)
    (t : Mixed wt k wt j y) (z : ℂ) :
    fold N r (z • x+y) = z • fold N r x + fold N r y :=
  funext fun q => (((fold_sum N r s q).const_smul z).add (fold_sum N r t q)).tsum_eq

omit [CompleteSpace E] in
theorem lift_linear [NormedSpace ℂ E] (f v : ℤ → E) (z : ℂ) :
    lift (z • f+v) = z • lift f + lift v := by
  funext m
  simp only [lift,Pi.add_apply,Pi.smul_apply]
  split
  · rfl
  rw [smul_zero,add_zero]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_sub
#print axioms MigrationGeometry.Carrier.LongPeriod.line_linear
#print axioms MigrationGeometry.Carrier.LongPeriod.lift_linear
