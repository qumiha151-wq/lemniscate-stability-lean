import Migration.Carrier.PeriodicCoefficient

/-! # Control the whole operator difference uniformly over the long physical window -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem Control.jac_coefficient :
    ∃ R : CellPoint → Fields →L[ℝ] ℝ, Coefficient J δ R ∧
      ∀ p ∈ region J δ, jacDelta Y p = p.1 • R p := by
  obtain ⟨R,w⟩ := h.expansion r
  have l : ∀ p ∈ region J δ, jacDelta Y p = p.1 • R p :=
    fun p hp => sub_eq_iff_eq_add'.mpr (w p hp).1
  exact ⟨R,coefficient_of_multiple (u := id) c (fun p hp => (w p hp).2.2.2)
    (fun _ b => b) r.jacDelta l,l⟩

theorem Control.operator_bound (g : Follows Y J) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J →
      ∀ x, ‖jac x (fields (track Y e) τ x) - jac x (frozen (da Y (slowTime e τ) (e*x)))‖
        ≤ C*|e| := by
  obtain ⟨R,v,l⟩ := h.jac_coefficient r c
  obtain ⟨C,p,w⟩ := v.bound
  refine ⟨C,p,?_⟩
  intro e he b τ ht x
  rw [h.base.track_fields g b ht]
  let q := (e,x,slowTime e τ,e*x)
  have d : q ∈ region J δ := ⟨he,ht⟩
  change ‖jacDelta Y q‖ ≤ C*|q.1|
  rw [l q d,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (w q d b) (abs_nonneg _)

theorem Control.variation_bound (g : Follows Y J) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J →
      ∀ x H, |linear (track Y e) H τ x -
        jac x (frozen (da Y (slowTime e τ) (e*x))) (fields H τ x)| ≤
          C*|e| * ‖fields H τ x‖ := by
  obtain ⟨C,p,b⟩ := h.operator_bound r c g
  refine ⟨C,p,?_⟩
  intro e he m τ ht x H
  have l := b e he m τ ht x
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.jac_coefficient
#print axioms MigrationGeometry.Carrier.Modulation.Control.operator_bound
#print axioms MigrationGeometry.Carrier.Modulation.Control.variation_bound
