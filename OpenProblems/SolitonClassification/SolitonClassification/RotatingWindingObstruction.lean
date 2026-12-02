import SolitonClassification.TranscendentalRotatingCurve

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- A specified continuation of a real curvature germ by local meromorphic values on
a covering of the complement of a closed set of complex arclengths. -/
structure PhysicalGermCover (k:ℝ→ℝ) (B:Set ℂ) (E:Type*) [TopologicalSpace E] where
  projection : E→(Bᶜ:Set ℂ)
  cover : IsCoveringMap projection
  value : E→ℂ
  start : E
  chart : ∀e,Joined start e → ∃g:ℂ→ℂ,MeromorphicNFAt g (projection e:ℂ) ∧
    value=ᶠ[𝓝 e] fun u=>g (projection u)
  seed : ℝ
  base : (projection start:ℂ)=(seed:ℂ)
  representative : ℂ→ℂ
  normal : MeromorphicNFAt representative (seed:ℂ)
  read : value=ᶠ[𝓝 start] fun u=>representative (projection u)
  agree : (fun s:ℝ=>representative (s:ℂ))=ᶠ[𝓝 seed] fun s=>(k s:ℂ)

open AlgebraicContinuation

theorem PhysicalGermCover.not_finite_local_winding {c:ClosedUnitFrenetCurve} {a b vx vy:ℝ}
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (transcendental:¬AlgebraicTrace c.k) {B:Set ℂ} (closed:IsClosed B) {E:Type*} [TopologicalSpace E]
    (C:PhysicalGermCover c.k B E) : ¬FiniteLocalWinding C.projection C.start := by
  intro finite
  obtain ⟨P,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have tr:=global_trace_from_finite_winding P c.period_pos closed C.cover C.value C.start finite C.chart
    C.base C.normal C.read (by simpa only [hk] using C.agree)
  exact transcendental (algebraic_of_global (hk ▸ tr))

/-- On a specified continuation cover, either the exceptional set has a finite
accumulation point or arbitrarily small punctured disks at one isolated value carry
an infinite orbit of a reachable sheet under repeated winding. -/
theorem PhysicalGermCover.accumulation_or_infinite_winding {c:ClosedUnitFrenetCurve}
    {a b vx vy:ℝ} (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (transcendental:¬AlgebraicTrace c.k) {B:Set ℂ} (closed:IsClosed B) {E:Type*} [TopologicalSpace E]
    (C:PhysicalGermCover c.k B E) :
    (∃x∈B,∀r:ℝ,0<r → ∃z∈ball x r,z≠x ∧ z∈B) ∨
      ∃x∈B,(∃R:ℝ,0<R ∧ ∀z∈ball x R,z≠x → z∉B) ∧
        ∀r:ℝ,0<r → ∃e:E,Joined C.start e ∧ (C.projection e:ℂ)∈ball x r ∧
          (windingEnds (fun u=>(C.projection u:ℂ)) x (C.projection e) e).Infinite := by
  classical
  by_cases iso : ∀x∈B,∃R:ℝ,0<R ∧ ∀z∈ball x R,z≠x → z∉B
  · right
    by_contra! finite
    apply C.not_finite_local_winding law transcendental closed
    intro x hx
    obtain ⟨R,rp,only⟩:=iso x hx
    obtain ⟨r,rr,ends⟩:=finite x hx (iso x hx)
    exact ⟨min R r,lt_min rp rr,fun z hz=>only z (ball_subset_ball (min_le_left _ _) hz),
      fun e he hy=>ends e he (ball_subset_ball (min_le_right _ _) hy)⟩
  · left
    push Not at iso
    exact iso

#print axioms PhysicalGermCover.accumulation_or_infinite_winding
end ClosedSimilarity.CurvatureContinuation

