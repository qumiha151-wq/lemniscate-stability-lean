import Migration.Carrier.Macro.FiniteApproximations

/-! # Approximation survives compositions and operator norm sums -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable {T : E →L[ℂ] F}

theorem Approximable.push (h : Approximable T) (A : F →L[ℂ] G) :
    Approximable (A.comp T) := by
  intro S c u
  let f := ContinuousLinearMap.compL ℂ E F G A
  apply h (S.comap f.toLinearMap) (c.preimage f.continuous)
  intro φ y
  change A.comp (φ.smulRight y) ∈ S
  rw [show A.comp (φ.smulRight y) = φ.smulRight (A y) by
    ext x
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul]]
  exact u _ _

theorem Approximable.pull (h : Approximable T) (A : G →L[ℂ] E) :
    Approximable (T.comp A) := by
  intro S c u
  let f := (ContinuousLinearMap.compL ℂ G E F).flip A
  apply h (S.comap f.toLinearMap) (c.preimage f.continuous)
  intro φ y
  change (φ.smulRight y).comp A ∈ S
  exact u (φ.comp A) y

theorem approximable_series {I : Type*} {P : I → E →L[ℂ] F}
    (s : HasSum P T) (h : ∀ i, Approximable (P i)) : Approximable T :=
  approximable_limit s (fun t => approximable_sum t h)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Approximable.push
#print axioms MigrationGeometry.Carrier.Macro.Approximable.pull
#print axioms MigrationGeometry.Carrier.Macro.approximable_series
