import SolitonClassification.EllipticWavePolynomial
import SolitonClassification.CountableCurvatureClassification

noncomputable section
open Complex Filter Set Function Polynomial
open scoped Topology Polynomial
namespace ClosedSimilarity.MeromorphicCurvature

/-- A nonzero polynomial relates curvature and a single complex wave on a set
of real arclengths having a finite accumulation point. -/
def AlgebraicWaveTrace (k : ℝ→ℝ) (ω : ℝ) : Prop :=
  ∃P : Polynomial (Polynomial ℂ),P≠0 ∧ ∃r : ℝ,∃ᶠ t in 𝓝[≠] r,
    (waveSpecialize P (k t:ℂ)).eval (waveValue ω t)=0

theorem elliptic_algebraic_wave_constant {k : ℝ→ℝ} (e : EllipticExtension k)
    {ω : ℝ} (nw : ω≠0) (relation : AlgebraicWaveTrace k ω) : ∀s,k s=k 0 := by
  obtain ⟨P,nP,law⟩:=relation
  obtain ⟨i,ni⟩ : ∃i,P.coeff i≠0 := by
    by_contra! no
    exact nP (Polynomial.ext (fun i=>by simpa using no i))
  let f:=fun s:ℝ=>(k s:ℂ)
  have coeff (s : ℝ) : (P.coeff i).IsRoot (f s) := by
    change (P.coeff i).eval (k s:ℂ)=0
    have eq := congrArg (fun Q : Polynomial ℂ=>Q.coeff i) (elliptic_wave_specialize_zero e nw P law s)
    simpa only [waveSpecialize,coeff_map,coeff_zero,coe_evalRingHom] using eq
  have small : (range f).Finite :=
    Set.Finite.subset (Polynomial.finite_setOfPred_isRoot ni) (by rintro _ ⟨s,rfl⟩;exact coeff s)
  have cs : Continuous f := continuous_iff_continuousAt.mpr (fun t=>by
    have eq : f=(fun s:ℝ=>e.extension (s:ℂ)) := funext (fun s=>(e.restrict_real s).symm)
    rw [eq]
    exact ContinuousAt.comp (f:=fun s:ℝ=>(s:ℂ)) (e.analytic_real t).continuousAt
      Complex.continuous_ofReal.continuousAt)
  have single := (isPreconnected_range cs).isDiscrete_iff_subsingleton.mp small.isDiscrete
  exact fun s=>Complex.ofReal_injective (single (mem_range_self s) (mem_range_self 0))

theorem algebraic_wave_constant_of_countable_trace {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (hL : 0<L) (traceH : CountableExceptionalTrace p.k) {ω : ℝ} (nw : ω≠0)
    (relation : AlgebraicWaveTrace p.k ω) : ∃K : ℝ,K≠0 ∧ ∀s,p.k s=K := by
  obtain c|osc:=(countable_exceptional_curvature_iff p hL).mp traceH
  · exact c
  have dk : deriv p.k=p.v := funext (fun s=>(p.dk s).deriv)
  have dv (s : ℝ) : HasDerivAt p.v (-2/9*p.k s^3) s := by
    have h:=osc s
    rw [dk,(p.dv s).deriv] at h
    exact (p.dv s).congr_deriv (by linarith only [h])
  obtain ⟨e⟩:=LemniscaticExtension.profile_oscillator_elliptic p hL dv
  have flat:=elliptic_algebraic_wave_constant e nw relation
  refine ⟨p.k 0,?_,flat⟩
  intro zero
  have vanish (t : ℝ) := (flat t).trans zero
  have positive := p.bending_pos_of_period hL
  simp [PeriodicSupportProfile.bending,vanish] at positive

end ClosedSimilarity.MeromorphicCurvature
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open MeromorphicCurvature

theorem algebraic_wave_circle_of_countable_trace (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (traceH : CountableExceptionalTrace c.k)
    {ω : ℝ} (nw : ω≠0) (relation : AlgebraicWaveTrace c.k ω) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨K,kn,flat⟩:=algebraic_wave_constant_of_countable_trace p c.period_pos
    (hk ▸ traceH) nw (hk ▸ relation)
  rw [hk] at flat
  obtain ⟨O,Z,zn,pos⟩:=c.low_bending_circle_parametrization K kn flat
  exact ⟨K,O,Z,kn,zn,flat,pos⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.MeromorphicCurvature.elliptic_algebraic_wave_constant
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.algebraic_wave_circle_of_countable_trace

