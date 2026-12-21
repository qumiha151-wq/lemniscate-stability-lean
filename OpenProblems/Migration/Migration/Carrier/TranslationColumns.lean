import Migration.Carrier.LowProjection

/-! # Exact splitting of the three low derivatives with separate tensor remainders -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
open Horizontal
variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem Control.low_identity {p : CellPoint} (hp : p ∈ region J δ) (a j w : ℂ) :
    jac p.2.1 (expanded Y p) (low a j w) =
      symbol p.1 p.2.1 (sample Y p).z (sample Y p).a a j w +
        p.1^2 * Modulation.sensitive Y p (a/drift) + jacDelta Y p (secondTime j w) := by
  have u : (sample Y p).z ≠ 0 := h.base.regular p.2.2.1 hp.2 p.2.2.2
  rw [low,map_add,h.column r p hp,← leading u,jacDelta,sub_apply,reference]
  ring

theorem Control.low_factors (c : IsCompact J) :
    ∃ (A : CellPoint → ℂ →L[ℝ] ℝ) (B : CellPoint → Fields →L[ℝ] ℝ),
      Coefficient J δ A ∧ Coefficient J δ B ∧
      ∀ p ∈ region J δ, ∀ a j w,
        jac p.2.1 (expanded Y p) (low a j w) =
          symbol p.1 p.2.1 (sample Y p).z (sample Y p).a a j w +
          p.1^2 * A p (a/drift) + p.1 * B p (secondTime j w) := by
  obtain ⟨B,d,l⟩ := h.jac_coefficient r c
  refine ⟨Modulation.sensitive Y,B,h.sensitive r c,d,?_⟩
  intro p hp a j w
  rw [h.low_identity r hp,l p hp]
  rfl

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.low_identity
#print axioms MigrationGeometry.Carrier.Modulation.Control.low_factors
