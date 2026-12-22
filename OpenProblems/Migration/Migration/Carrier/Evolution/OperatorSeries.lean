import Migration.Carrier.Evolution.RatePath

/-! # Sum bounded linear operators under entrywise estimates without special choices of function spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution

theorem operator_series {I E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {C : I → ℝ} (T : I → E →L[ℂ] F) (c : ∀ i, 0 ≤ C i)
    (s : Summable C) (p : ∀ i x, ‖T i x‖ ≤ C i * ‖x‖) :
    ∃ R : E →L[ℂ] F, ∀ x, HasSum (fun i => T i x) (R x) := by
  have v : Summable (fun i => ‖T i‖) :=
    s.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (T i).opNorm_le_bound (c i) (p i))
  exact ⟨∑' i, T i,fun x => (ContinuousLinearMap.apply ℂ F x).hasSum v.of_norm.hasSum⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.operator_series
