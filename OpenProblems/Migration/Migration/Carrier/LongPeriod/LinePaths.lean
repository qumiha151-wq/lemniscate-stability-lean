import Migration.Carrier.LongPeriod.InputRow

/-! # Restriction commutes with time evaluation, linear maps and integrated time derivatives -/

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

variable {a b : ℝ}
  [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem line_map (N r : ℤ) (s : Mixed wt k wt j x) (L : E →L[ℂ] F) (q : ℤ) :
    L (fold N r x q) = fold N r (fun m => L ∘ x m) q :=
  (L.hasSum (fold_sum N r s q)).tsum_eq.symm

theorem line_evolves (N r : ℤ) (S : Scale a b E)
    {y : ℤ → ℤ → Paths a b} (v : Mixed wt k wt j y) (s : Mixed wt k wt j x)
    (h : ∀ m l, Evolves (y m l) (S.into (x m l))) (q : ℤ) :
    Evolves (fold N r y q) (S.into (fold N r x q)) :=
  evolves_sum (fun l => h (slow N r q l) l) (fold_sum N r v q)
    (S.into.hasSum (fold_sum N r s q))

omit [CompleteSpace E] in
theorem line_value (N r : ℤ) (S : Scale a b E)
    {y : ℤ → ℤ → Paths a b} (v : Mixed wt k wt j y) :
    S.out ∘ fold N r y = fold N r (Frozen.pathValue S y) :=
  funext fun q => line_map N r v S.out q

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_map
#print axioms MigrationGeometry.Carrier.LongPeriod.line_evolves
#print axioms MigrationGeometry.Carrier.LongPeriod.line_value
