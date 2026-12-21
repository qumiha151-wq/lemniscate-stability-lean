import PenalizedMigration.Carrier.PenaltyMargin

/-! # One initial curve, observation time and separating line for a coefficient interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

structure Common (R Γ B a : ℝ) (X : ℝ → ℂ) : Prop where
  duration : 0 < R
  allowance : 0 < a
  simple : Embedded X
  smooth : ContDiff ℝ ∞ X
  flows : ∀ γ ∈ Icc 0 Γ, ∃ F : ℝ → ℝ → ℂ, Physical R γ F ∧ F 0 = X ∧
    Window (-Complex.I) 0 B a X (F R)

theorem Common.result (h : Common R Γ B a X) (p : 0 ≤ B) (g : γ ∈ Icc 0 Γ) :
    ∃ F : ℝ → ℝ → ℂ, Physical R γ F ∧ F 0 = X ∧
      B * length X + a < gap (-Complex.I) X (F R) ∧
      ∀ x, 0 < (X x).im ∧ (F R x).im < -(B * length X + a) ∧ (F R x).im < 0 := by
  obtain ⟨F,d,i,w⟩ := h.flows γ g
  exact ⟨F,d,i,w.strict,above_below w (d.slices _ (right_mem_Icc.mpr d.pos.le)).1
    p h.allowance.le⟩

theorem Local.closed (h : Local R v r B a X) :
    ∃ δ, 0 < δ ∧ ∀ γ ∈ Icc 0 δ, ∃ F : ℝ → ℝ → ℂ, Physical R γ F ∧ F 0 = X ∧
      Window v r B a X (F R) :=
  mem_nhdsGE_iff_exists_Icc_subset.mp h

theorem Local.base (h : Local R v r B a X) :
    ∃ F : ℝ → ℝ → ℂ, Physical R 0 F ∧ F 0 = X ∧ Window v r B a X (F R) := by
  obtain ⟨δ,p,k⟩ := h.closed
  exact k 0 (left_mem_Icc.mpr p.le)

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Common.result
#print axioms MigrationGeometry.Carrier.Gap.Penalty.Local.closed
