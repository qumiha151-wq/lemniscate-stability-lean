import PenalizedMigration.Carrier.PenaltyFamily

/-! # Simultaneous rescaling requires control only on the compressed coefficient interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

variable {c δ : ℝ}

theorem rescale_closed (p : 0 < a) (u : ‖v‖ = 1)
    (h : ∀ γ ∈ Icc 0 δ, ∃ F : ℝ → ℝ → ℂ, Physical R γ F ∧ F 0 = X ∧
      Window v r B a X (F R))
    (d : 0 ≤ Γ) (k : 0 < c) (l : c^2 * Γ ≤ δ) :
    Common (c^4*R) Γ B (c*a) ((place r k u).curve X) := by
  let S := place r k u
  have j := (mul_nonneg (sq_nonneg c) d).trans l
  obtain ⟨F,e,i,w⟩ := h 0 (left_mem_Icc.mpr j)
  have b : ContDiff ℝ ∞ X := by
    rw [← i]
    exact (e.slices 0 (left_mem_Icc.mpr e.pos.le)).2.1
  refine ⟨mul_pos (pow_pos k 4) e.pos,mul_pos k p,S.embedded w.init,S.smooth b,?_⟩
  intro γ g
  have m : c^2*γ ∈ Icc 0 δ :=
    ⟨mul_nonneg (sq_nonneg c) g.1,(mul_le_mul_of_nonneg_left g.2 (sq_nonneg c)).trans l⟩
  obtain ⟨G,z,y,f⟩ := h _ m
  refine ⟨S.transport G,physical_scale S z,?_,?_⟩
  · rw [Similarity.at_start,y]
  change Window _ _ _ _ _ (S.transport G (S.scale^4*R))
  rw [Similarity.at_end]
  exact f.horizontal k

theorem Local.intervals (h : Local R v r B a X) (p : 0 < a) (u : ‖v‖ = 1) :
    ∃ δ, 0 < δ ∧ ∀ Γ : ℝ, 0 ≤ Γ → ∀ c : ℝ, ∀ k : 0 < c, c^2 * Γ ≤ δ →
      Common (c^4*R) Γ B (c*a) ((place r k u).curve X) := by
  obtain ⟨δ,q,b⟩ := h.closed
  exact ⟨δ,q,fun _ d _ k l => rescale_closed p u b d k l⟩

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.rescale_closed
#print axioms MigrationGeometry.Carrier.Gap.Penalty.Local.intervals
