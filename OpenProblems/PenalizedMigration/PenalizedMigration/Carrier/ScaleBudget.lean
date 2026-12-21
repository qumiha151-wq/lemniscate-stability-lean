import PenalizedMigration.Carrier.CoefficientTransfer

/-! # A dimensionless condition on the largest penalty and the target length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

/-- The allowable product of the maximum coefficient with length squared
does not depend on the chosen unit of length. -/
theorem Local.budget (h : Local R v r B a X) (p : 0 < a) :
    ∃ D τ b : ℝ, 0 < D ∧ 0 < τ ∧ 0 < b ∧
      ∀ Γ L : ℝ, 0 ≤ Γ → 0 < L → Γ * L^2 ≤ D →
        ∃ U : ℝ → ℂ, length U = L ∧ energy U * L = energy X * length X ∧
          Common (L^4*τ) Γ B (L*b) U := by
  obtain ⟨F,z,_,w⟩ := h.base
  obtain ⟨δ,d,t⟩ := h.intervals p w.unit
  have o := w.init.length_pos
  refine ⟨δ*length X^2,R/length X^4,a/length X,mul_pos d (pow_pos o 2),
    div_pos z.pos (pow_pos o 4),div_pos p o,?_⟩
  intro Γ L g l k
  let c := L / length X
  have e : 0 < c := div_pos l o
  let S := place r e w.unit
  have j : c^2 * Γ ≤ δ := by
    rw [show c = L/length X from rfl,div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos o 2),
      mul_comm (L^2)]
    exact k
  refine ⟨S.curve X,?_,?_,?_⟩
  · rw [Similarity.length]
    exact div_mul_cancel₀ _ o.ne'
  · rw [Similarity.energy]
    change (L/length X)⁻¹ * energy X * L = _
    field_simp
  rw [show L^4 * (R/length X^4) = c^4*R by unfold c; rw [div_pow]; ring,
    show L*(a/length X) = c*a by unfold c; ring]
  exact t Γ g _ e j

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Local.budget
