import SolitonClassification.Limits.PolynomialAnalytic

/-! # The vertical derivative on the full path space is the identity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem vertical_unit (q : ℝ) :
    (fderiv ℝ residual ((0,q),base q) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) Box).IsInvertible := by
  have a := (residual_cd.differentiable (by norm_num) ((0,q),base q)).hasFDerivAt
  have d : HasFDerivAt (fun z => residual ((0,q),z))
      (fderiv ℝ residual ((0,q),base q) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) Box)
      (base q) := a.comp _ (hasFDerivAt_prodMk_right _ _)
  simp only [residual_zero] at d
  have i := (hasFDerivAt_id (𝕜:=ℝ) (base q)).sub_const (base q)
  rw [d.unique i]
  exact ContinuousLinearMap.isInvertible_equiv (f:=ContinuousLinearEquiv.refl ℝ Box)

theorem path_graph (q : ℝ) :
    ∃ f : ℝ × ℝ → Box, AnalyticAt ℝ f (0,q) ∧ f (0,q)=base q ∧
      (∀ᶠ p in 𝓝 ((0,q) : ℝ × ℝ), residual (p,f p)=0) ∧
      (∀ᶠ p in 𝓝 (((0:ℝ),q),base q), residual p=0 ↔ f p.1=p.2) := by
  have h : ContDiffAt ℝ ω residual ((0,q),base q) := residual_cd.contDiffAt
  have n : (ω : ℕ∞ω)≠0 := by norm_num
  have k := vertical_unit q
  refine ⟨h.implicitFunction n k,(h.contDiffAt_implicitFunction n k).analyticAt,
    h.implicitFunction_apply_self n k,?_,?_⟩
  · simpa only [residual_zero,sub_self] using h.eventually_apply_implicitFunction n k
  simpa only [residual_zero,sub_self] using h.eventually_apply_eq_iff_implicitFunction n k

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.vertical_unit
#print axioms ClosedSimilarity.Limits.Branch.path_graph
