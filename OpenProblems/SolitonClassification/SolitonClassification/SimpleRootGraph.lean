import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Complex Filter Set
open scoped Topology ContDiff
namespace ClosedSimilarity.AlgebraicRoot

theorem simple_vertical_derivative {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (analytic : AnalyticAt ℂ F (x,w)) (nz : deriv (fun v=>F (x,v)) w≠0) :
    (fderiv ℂ F (x,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  have part : HasFDerivAt (fun v=>F (x,v)) (fderiv ℂ F (x,w) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ) w :=
    analytic.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right _ _)
  have eqv := part.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz
  rw [← part.fderiv,eqv.fderiv]
  exact ContinuousLinearMap.isInvertible_equiv

/-- At a simple zero the entire nearby zero set is the graph of one holomorphic function. -/
theorem simple_root_graph {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (analytic : AnalyticAt ℂ F (x,w)) (zero : F (x,w)=0)
    (simple : (fderiv ℂ F (x,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x=w ∧
      (∀ᶠ z in 𝓝 x, F (z,g z)=0) ∧
      (∀ᶠ v in 𝓝 (x,w), F v=0 ↔ g v.1=v.2) := by
  have smooth : ContDiffAt ℂ ω F (x,w) := analytic.contDiffAt
  have nz : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨smooth.implicitFunction nz simple,
    (smooth.contDiffAt_implicitFunction nz simple).analyticAt,
    smooth.implicitFunction_apply_self nz simple,?_,?_⟩
  · simpa only [←zero] using smooth.eventually_apply_implicitFunction nz simple
  · simpa only [←zero] using smooth.eventually_apply_eq_iff_implicitFunction nz simple

end ClosedSimilarity.AlgebraicRoot
