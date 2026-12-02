import SolitonClassification.StripArclengthDomain
import SolitonClassification.ContinuationRealTrace
import SolitonClassification.MeromorphicScalarEquation

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature CurvatureContinuation

/-- The physical stress law on real arclength determines the ordinary residual
as a meromorphic germ at every point of the extension strip. -/
theorem strip_residual_germ {a b L H:ℝ} (p : PeriodicSupportProfile a b L) (hH:0<H)
    {f:ℂ→ℂ} (mf:MeromorphicOn f (strip H)) (axis:∀t:ℝ,AnalyticAt ℂ f (t:ℂ))
    (rep:∀t:ℝ,f (t:ℂ)=(p.k t:ℂ)) {z:ℂ} (hz:z∈strip H) :
    ordinaryResidual a b f =ᶠ[𝓝[≠] z] fun _=>0 := by
  let r:=ordinaryResidual a b f
  have m : MeromorphicOn r (strip H) := fun w hw=>meromorphicAt_ordinaryResidual (mf w hw) _ _
  have h0 : (0:ℂ)∈strip H := by simpa [strip] using hH
  have germ : r=ᶠ[𝓝[≠] (0:ℂ)] fun _=>0 := by
    apply ((m 0 h0).frequently_zero_iff_eventuallyEq_zero).mp
    by_contra! no
    obtain ⟨s,ns⟩:=((real_axis_punctured 0).eventually no).exists
    exact ns (residual_on_real_trace p axis rep s)
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra h
  exact (m.meromorphicOrderAt_ne_top_of_isPreconnected (strip_convex H).isPreconnected hz h0 h)
    (meromorphicOrderAt_eq_top_iff.mpr germ)

theorem strip_residual_eq_zero {a b L H:ℝ} (p : PeriodicSupportProfile a b L) (hH:0<H)
    {f:ℂ→ℂ} (mf:MeromorphicOn f (strip H)) (axis:∀t:ℝ,AnalyticAt ℂ f (t:ℂ))
    (rep:∀t:ℝ,f (t:ℂ)=(p.k t:ℂ)) {z:ℂ} (hz:z∈strip H) (reg:AnalyticAt ℂ f z) :
    ordinaryResidual a b f z=0 := by
  have ar : AnalyticAt ℂ (ordinaryResidual a b f) z := by
    unfold ordinaryResidual ordinaryQuadratic ordinaryQuartic
    fun_prop (disch := assumption)
  have h := strip_residual_germ p hH mf axis rep hz
  exact ((ar.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp h).eq_of_nhds

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.strip_residual_eq_zero
