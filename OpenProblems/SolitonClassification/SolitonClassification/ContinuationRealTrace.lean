import SolitonClassification.MeromorphicClosedProfile
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Filter Set
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature

theorem real_axis_punctured (s:ℝ) :
    Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] s) (𝓝[≠] (s:ℂ)) := by
  apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
  intro y hy
  simpa using hy

/-- A single real germ determines the entire real trace of a globally
meromorphic function in normal form. No poles can occur on the real axis. -/
theorem trace_from_one_germ {f:ℂ→ℂ} (nf:∀z,MeromorphicNFAt f z) {k:ℝ→ℝ}
    (ak:∀s,AnalyticAt ℝ k s) {t₀:ℝ}
    (initial:(fun t:ℝ=>f (t:ℂ))=ᶠ[𝓝 t₀] fun t=>(k t:ℂ)) :
    (∀s:ℝ,AnalyticAt ℂ f (s:ℂ)) ∧ ∀s:ℝ,f (s:ℂ)=(k s:ℂ) := by
  let F (t:ℝ) := f (t:ℂ)
  let K (t:ℝ) := (k t:ℂ)
  have castA (s:ℝ) : AnalyticAt ℝ ((↑):ℝ→ℂ) s := Complex.ofRealCLM.analyticAt s
  have mf (s:ℝ) : MeromorphicAt F s :=
    (nf (s:ℂ)).meromorphicAt.comp_analyticAt (g:=((↑):ℝ→ℂ)) (castA s)
  have kt (s:ℝ) : AnalyticAt ℝ K s := (castA (k s)).comp (ak s)
  have md : MeromorphicOn (fun t=>F t-K t) univ := fun s _=>(mf s).sub (kt s).meromorphicAt
  have m0 : meromorphicOrderAt (fun t=>F t-K t) t₀=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((initial.filter_mono nhdsWithin_le_nhds).mono
      (fun _ e=>sub_eq_zero.mpr e))
  have matchAt (s:ℝ) : F=ᶠ[𝓝[≠] s] K := by
    have top : meromorphicOrderAt (fun t=>F t-K t) s=⊤ := by
      by_contra ne
      exact (md.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ s)
        (mem_univ t₀) ne) m0
    exact (meromorphicOrderAt_eq_top_iff.mp top).mono (fun _ e=>sub_eq_zero.mp e)
  have reg (s:ℝ) : AnalyticAt ℂ f (s:ℂ) := by
    apply (nf _).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_contra! neg
    have infinite := (tendsto_cobounded_of_meromorphicOrderAt_neg neg).comp (real_axis_punctured s)
    have finite : Tendsto F (𝓝[≠] s) (𝓝 (K s)) := (kt s).continuousAt.continuousWithinAt.tendsto.congr' (matchAt s).symm
    exact (not_tendsto_atTop_of_tendsto_nhds finite.norm)
      ((tendsto_norm_atTop_iff_cobounded).mpr infinite)
  refine ⟨reg,fun s=>?_⟩
  have cf : ContinuousAt F s := (reg s).continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact ((cf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (kt s).continuousAt).mp (matchAt s)).eq_of_nhds

#print axioms trace_from_one_germ
end ClosedSimilarity.CurvatureContinuation
