import SolitonClassification.Reflection.PointwiseDerivative

/-! # Smooth substitution without global assumptions on the field -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Pointwise

variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth {U : Set E} {f : E → F} (i : IsOpen U) (h : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (post f : C(X,E) → C(X,F)) (domain X U) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ a => (derivative i h a).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (domain_open i)]
    refine ⟨fun z a => (derivative i h a).hasFDerivAt.differentiableAt.differentiableWithinAt,
      fun e => ?_,?_⟩
    · simp at e
    have k := ih (h.fderiv_of_isOpen i (m:=∞) (by simp))
    apply (action.contDiff.comp_contDiffOn k).congr
    exact fun z a => (derivative i h a).hasFDerivAt.fderiv

end Pointwise

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.smooth
