import SolitonClassification.ContinuationRealTrace
import SolitonClassification.FiniteStripClassification

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open CurvatureContinuation

/-- Complex analyticity on the real axis follows from meromorphicity on
the strip and agreement with a continuous physical trace there. The
normalized representative removes arbitrary choices of pole values. -/
theorem stripTrace_of_meromorphic_real_values {k : ℝ → ℝ} {H : ℝ} {G : ℂ → ℂ}
    (hp : 0<H) (cont : Continuous k) (mg : MeromorphicOn G (strip H))
    (real : ∀s:ℝ, G (s:ℂ)=(k s:ℂ)) : StripTrace k H := by
  let g := toMeromorphicNFOn G (strip H)
  have nf : MeromorphicNFOn g (strip H) := meromorphicNFOn_toMeromorphicNFOn _ _
  have regular (s : ℝ) : AnalyticAt ℂ g (s:ℂ) ∧ g (s:ℂ)=(k s:ℂ) := by
    have inside : (s:ℂ)∈strip H := by simpa [strip] using hp
    have eq : g=ᶠ[𝓝[≠] (s:ℂ)] G := mg.toMeromorphicNFOn_eq_self_on_nhdsNE inside
    have tr : (fun x:ℝ => g (x:ℂ))=ᶠ[𝓝[≠] s] fun x=>(k x:ℂ) :=
      ((real_axis_punctured s).eventually eq).mono (fun x h=>h.trans (real x))
    have lim : Tendsto (fun x:ℝ=>g (x:ℂ)) (𝓝[≠] s) (𝓝 (k s:ℂ)) :=
      (continuous_ofReal.comp cont).continuousAt.continuousWithinAt.tendsto.congr' tr.symm
    have ag : AnalyticAt ℂ g (s:ℂ) := by
      apply (nf inside).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      by_contra! neg
      have inf := (tendsto_cobounded_of_meromorphicOrderAt_neg neg).comp (real_axis_punctured s)
      exact (not_tendsto_atTop_of_tendsto_nhds lim.norm) (tendsto_norm_atTop_iff_cobounded.mpr inf)
    have limG : Tendsto (fun x:ℝ=>g (x:ℂ)) (𝓝[≠] s) (𝓝 (g (s:ℂ))) :=
      (ag.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
    exact ⟨ag,tendsto_nhds_unique limG lim⟩
  exact ⟨g,nf.meromorphicOn,fun s=>(regular s).1,fun s=>(regular s).2⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.stripTrace_of_meromorphic_real_values
