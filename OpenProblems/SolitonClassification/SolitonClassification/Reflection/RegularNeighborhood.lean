import SolitonClassification.Reflection.DiagonalMaps

/-! # A regular partial derivative persists on a neighborhood -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem nearby {f : P × E → E} {x : P × E}
    (h : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ f v)
    (j : IsUnit (fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ P E)) :
    ∀ᶠ v in 𝓝 x, RegularAt f v := by
  have c := (h.self_of_nhds.continuousAt_fderiv (by simp)).clm_comp
    (continuousAt_const (y:=ContinuousLinearMap.inr ℝ P E))
  have k := c (Units.isOpen.mem_nhds j)
  filter_upwards [h,k] with v s e
  refine ⟨s,?_⟩
  change IsUnit (fderiv ℝ f v ∘L ContinuousLinearMap.inr ℝ P E) at e
  obtain ⟨w,t⟩ := e
  rw [←t]
  exact ContinuousLinearMap.IsInvertible.of_inverse (g:=↑w⁻¹) w.val_inv w.inv_val

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.nearby
