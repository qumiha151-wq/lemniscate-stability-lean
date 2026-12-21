import Migration.Carrier.ParameterJets

/-! # The corrected defect in every fixed smooth norm, with independent slow and fast phases -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ : ℝ}

def cellError (Y : ℝ → ℝ → ℂ) (e : ℝ) (q : ℝ × ℝ × ℝ) :=
  e^2 * profile Y (e,q)

theorem Control.smooth_error (h : Control Y J δ) (c : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, ∀ q ∈ box J,
      ‖iteratedFDeriv ℝ k (cellError Y e) q‖ ≤ C*e^2 := by
  let f := fun e q => profile Y (e,q)
  have d : ∀ p ∈ slab J δ, ContDiffAt ℝ ∞ (Function.uncurry f) p :=
    fun p hp => h.base.profile_smooth hp.2.2.1 (h.nz p hp)
  obtain ⟨M,b⟩ := parameter_bound (isCompact_Icc.prod (compact_box c)) d k
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro e he q hq
  have s : ContDiffAt ℝ ∞ (f e) q :=
    (d (e,q) ⟨he,hq⟩).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have r : ContDiffAt ℝ (k:ℕ∞ω) (f e) q :=
    s.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))
  change ‖iteratedFDeriv ℝ k (e^2 • f e) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply r,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((b (e,q) ⟨he,hq⟩).trans (le_max_right _ _)) (sq_nonneg _)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.smooth_error
