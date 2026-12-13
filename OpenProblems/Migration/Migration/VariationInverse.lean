import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
open Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- It suffices to control increments from the base point.  The derivative of
the perturbation then lies in the open operator ball of radius one. -/
theorem smooth_local_inverse_both {G : E → E} (sm : ContDiff ℝ ∞ G) {x : E} {K : ℝ}
    (hk : K < 1) (lip : ∀ᶠ z in 𝓝 x, ‖G z - G x‖ ≤ K * ‖z-x‖) :
    ∃ L : E → E, ContDiffAt ℝ ∞ L (x-G x) ∧
      (∀ᶠ z in 𝓝 x, L (z-G z) = z) ∧
      (∀ᶠ y in 𝓝 (x-G x), L y - G (L y) = y) := by
  have small : ‖fderiv ℝ G x‖ < 1 := by
    apply lt_of_le_of_lt _ (max_lt hk zero_lt_one)
    apply norm_fderiv_le_of_lip' ℝ (le_max_right K 0)
    filter_upwards [lip] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ G x) small)
  let F := fun z => z - G z
  have cs : ContDiffAt ℝ ∞ F x := (contDiff_id.sub sm).contDiffAt
  have d : HasFDerivAt F (e : E →L[ℝ] E) x :=
    (hasFDerivAt_id x).sub ((sm.differentiable (by simp) x).hasFDerivAt)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := cs.hasStrictFDerivAt' d hn
  exact ⟨cs.localInverse d hn, cs.to_localInverse d hn,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

theorem smooth_local_inverse {G : E → E} (sm : ContDiff ℝ ∞ G) {x : E} {K : ℝ}
    (hk : K < 1) (lip : ∀ᶠ z in 𝓝 x, ‖G z - G x‖ ≤ K * ‖z-x‖) :
    ∃ L : E → E, ContDiffAt ℝ ∞ L (x-G x) ∧ (∀ᶠ z in 𝓝 x, L (z-G z) = z) := by
  obtain ⟨L, hL, left, _⟩ := smooth_local_inverse_both sm hk lip
  exact ⟨L, hL, left⟩

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.smooth_local_inverse_both
#print axioms MigrationGeometry.RestartDuhamel.smooth_local_inverse
