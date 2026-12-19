import SolitonClassification.Limits.CycleAverages

/-! # An analytic implicit graph for a scalar section equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem scalar_graph {F : ℝ × ℝ → ℝ} {x q d : ℝ} (u : AnalyticAt ℝ F (x,q))
    (j : F (x,q)=0) (i : HasDerivAt (fun y => F (x,y)) d q) (n : d≠0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x=q ∧ (∀ᶠ t in 𝓝 x, F (t,g t)=0) ∧
      ∀ᶠ p in 𝓝 (x,q), F p=0 ↔ g p.1=p.2 := by
  have a := u.differentiableAt.hasFDerivAt
  have v : HasFDerivAt (fun y => F (x,y))
      (fderiv ℝ F (x,q) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) q :=
    a.comp _ (hasFDerivAt_prodMk_right _ _)
  have k : (fderiv ℝ F (x,q) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [v.unique (i.hasFDerivAt_equiv n)]
    exact ContinuousLinearMap.isInvertible_equiv
  have h : ContDiffAt ℝ ω F (x,q) := u.contDiffAt
  have l : (ω : ℕ∞ω)≠0 := by norm_num
  refine ⟨h.implicitFunction l k,(h.contDiffAt_implicitFunction l k).analyticAt,
    h.implicitFunction_apply_self l k,?_,?_⟩
  · simpa only [j] using h.eventually_apply_implicitFunction l k
  simpa only [j] using h.eventually_apply_eq_iff_implicitFunction l k

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.scalar_graph
