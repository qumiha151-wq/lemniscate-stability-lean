import Migration.Carrier.Evolution.SlowEquation

/-! # Exchange two absolutely convergent sums with prescribed row and column sums -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution

theorem swap_series {I J E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {p : I → J → E} {x : I → E} {y : J → E} {z : E}
    (s : Summable (Function.uncurry p))
    (r : ∀ i, HasSum (p i) (x i)) (c : ∀ j, HasSum (fun i => p i j) (y j))
    (h : HasSum x z) : HasSum y z := by
  have u := (s.hasSum.prod_fiberwise r).unique h
  have w := (Equiv.prodComm J I).hasSum_iff.mpr (u ▸ s.hasSum : HasSum (Function.uncurry p) z)
  exact w.prod_fiberwise c

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.swap_series
