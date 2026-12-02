import SolitonClassification.ContinuationCoverAtlas
import SolitonClassification.ContinuationPhysical
import SolitonClassification.ContinuationPhysicalSeed

noncomputable section
open Complex Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature ComplexStress

/-- A covering of the ordinary complex arclengths, whose values locally
represent meromorphic germs on accessible sheets. Only the initial germ is
matched to the real curvature. It determines the equation on every transported
sheet. Finite monodromy is imposed separately about each exceptional point. -/
theorem global_trace_from_finite_winding {a b L:ℝ} (P:PeriodicSupportProfile a b L) (hL:0<L)
    {B:Set ℂ} (closed:IsClosed B) {E:Type*} [TopologicalSpace E] {p:E→(Bᶜ:Set ℂ)}
    (cov:IsCoveringMap p) (v:E→ℂ) (e₀:E) (wind:FiniteLocalWinding p e₀)
    (charts:∀e:E,Joined e₀ e → ∃g:ℂ→ℂ,MeromorphicNFAt g (p e:ℂ) ∧
      v=ᶠ[𝓝 e] (fun u=>g (p u))) {t:ℝ} (start:(p e₀:ℂ)=(t:ℂ)) {f:ℂ→ℂ}
    (nf:MeromorphicNFAt f (t:ℂ)) (read:v=ᶠ[𝓝 e₀] (fun u=>f (p u)))
    (realSeed:(fun s:ℝ=>f (s:ℂ))=ᶠ[𝓝 t] (fun s=>(P.k s:ℂ))) : GlobalMeromorphicTrace P.k := by
  let proj:=fun e:E=>(p e:ℂ)
  have hp : Continuous proj := continuous_subtype_val.comp cov.continuous
  have op : IsOpenMap proj := closed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap.comp cov.isOpenMap
  have base : Follows proj v a b e₀ := by
    refine ⟨f,?_,read,?_⟩
    · simpa only [proj,start] using nf
    · simpa only [proj,start] using equation_from_real_chart P nf realSeed
  have propagated (e:E) (reachable:Joined e₀ e) : Follows proj v a b e :=
    follows_on_component proj hp op v a b e₀ charts base reachable
  have atlas:=finitePowerAtlas_of_cover (a:=a) (b:=b) closed cov v e₀ propagated wind
  have ok : (t:ℂ)∉B := start ▸ (p e₀).property
  have ad : (accessibleGerms p cov.continuous v e₀).admits (t:ℂ) f :=
    ⟨nf,e₀,Joined.refl e₀,start,read⟩
  have realAnalytic (s:ℝ) : AnalyticAt ℝ P.k s := by
    have h := AnalyticAt.comp (f:=fun t:ℝ=>(P.k t:ℂ)) (x:=s)
      (Complex.reCLM.analyticAt (P.k s:ℂ)) (physical_real_analytic P (stress_uniform_existence a b) s)
    exact h
  exact atlas.real_trace (P.dilation_pos hL) realAnalytic ok ad realSeed

end ClosedSimilarity.CurvatureContinuation
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureContinuation MeromorphicCurvature

theorem finite_monodromy_circle_or_bernoulli (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {B:Set ℂ} (closed:IsClosed B) {E:Type*} [TopologicalSpace E]
    {p:E→(Bᶜ:Set ℂ)} (cov:IsCoveringMap p) (v:E→ℂ) (e₀:E) (wind:FiniteLocalWinding p e₀)
    (charts:∀e:E,Joined e₀ e → ∃g:ℂ→ℂ,MeromorphicNFAt g (p e:ℂ) ∧
      v=ᶠ[𝓝 e] (fun u=>g (p u))) {t:ℝ} (start:(p e₀:ℂ)=(t:ℂ)) {f:ℂ→ℂ}
    (nf:MeromorphicNFAt f (t:ℂ)) (read:v=ᶠ[𝓝 e₀] (fun u=>f (p u)))
    (realSeed:(fun s:ℝ=>f (s:ℂ))=ᶠ[𝓝 t] (fun s=>(c.k s:ℂ))) :
    (∃(K : ℝ) (O Z : ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  obtain ⟨P,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have tr:=global_trace_from_finite_winding P c.period_pos closed cov v e₀ wind charts start nf read
    (by simpa only [hk] using realSeed)
  exact c.meromorphic_curvature_circle_or_bernoulli a b vx vy law (hk ▸ tr)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.finite_monodromy_circle_or_bernoulli
