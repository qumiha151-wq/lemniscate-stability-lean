import SolitonClassification.ArcQuad
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- A regular analytic parametrization at constant speed. -/
structure Regular (z : ℝ → ℂ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ω z
  pos : 0<a
  rate : ∀ s, ‖deriv z s‖=a

variable {z w : ℝ → ℂ} {a b s t : ℝ} {u v : ℕ → ℝ}

theorem Regular.derivative (d : Regular z a) (s : ℝ) :
    HasDerivAt z (deriv z s) s := ((d.smooth.differentiable (by simp)) s).hasDerivAt

theorem Regular.direction (d : Regular z a) (s : ℝ) :
    ∃ L : ℂ →L[ℝ] ℝ, L (deriv z s)≠0 := by
  by_cases q : (deriv z s).re=0
  · refine ⟨Complex.imCLM,fun e => ?_⟩
    have h : deriv z s=0 := Complex.ext q e
    have f := d.rate s
    rw [h,norm_zero] at f
    exact d.pos.ne f
  · exact ⟨Complex.reCLM,q⟩

theorem Regular.chart (d : Regular z a) (s : ℝ) :
    ∃ (L : ℂ →L[ℝ] ℝ) (f : ℝ → ℝ), ContDiffAt ℝ ω f (L (z s)) ∧
      ∀ᶠ x in 𝓝 s, f (L (z x))=x := by
  obtain ⟨L,h⟩ := d.direction s
  have f : ContDiffAt ℝ ω (L ∘ z) s := (L.contDiff.comp d.smooth).contDiffAt
  have e := (L.hasFDerivAt.comp_hasDerivAt s (d.derivative s)).hasFDerivAt_equiv h
  have n : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨L,f.localInverse e n,f.to_localInverse e n,
    (f.hasStrictFDerivAt' e n).eventually_left_inverse⟩

/-- Infinitely many coincidences give a local change of label.
No graph direction is prescribed for the second branch. -/
theorem local_alignment (d : Regular z a) (e : Regular w b)
    (lu : Tendsto u atTop (𝓝 s)) (lv : Tendsto v atTop (𝓝[≠] t))
    (eq : ∀ n, z (u n)=w (v n)) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h t ∧ h t=s ∧ w =ᶠ[𝓝 t] z ∘ h := by
  have j : z s=w t := tendsto_nhds_unique_of_eventuallyEq
    ((d.smooth.continuous.tendsto s).comp lu)
    ((e.smooth.continuous.tendsto t).comp (tendsto_nhdsWithin_iff.mp lv).1)
    (Eventually.of_forall eq)
  obtain ⟨L,f,c,r⟩ := d.chart s
  let h := f ∘ L ∘ w
  have a : AnalyticAt ℝ h t := by
    rw [j] at c
    exact (c.comp t (L.contDiff.comp e.smooth).contDiffAt).analyticAt
  have q : h t=s := by simp only [h,Function.comp_apply,←j]; exact r.self_of_nhds
  refine ⟨h,a,q,?_⟩
  have y : AnalyticAt ℝ (z ∘ h) t :=
    d.smooth.contDiffAt.analyticAt.comp a
  apply (e.smooth.contDiffAt.analyticAt.frequently_eq_iff_eventually_eq y).mp
  apply lv.frequently
  apply Eventually.frequently
  filter_upwards [lu.eventually r] with n hn
  simp only [Function.comp_apply,h,←eq n,hn]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.chart
#print axioms ClosedSimilarity.ShapeMoments.Shooting.local_alignment
