import SolitonClassification.MeromorphicAlgebraicTrace
import SolitonClassification.MeromorphicCoefficientSeed

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.AlgebraicContinuation
open MeromorphicCurvature AlgebraicRoot

theorem global_of_algebraic {a b L : ℝ} (p : PeriodicSupportProfile a b L) (hL : 0<L)
    (relation : AlgebraicTrace p.k) : GlobalMeromorphicTrace p.k := by
  obtain ⟨P,nz,s,seed⟩:=relation
  obtain ⟨n,pn,A,B,closed,disc,regular,t,good,start⟩:=minimal_relation
    (ComplexStress.physical_real_analytic p (ComplexStress.stress_uniform_existence a b)) P nz seed
  have spec (z : ℂ) : fiber (monicForm A) z = fiberPolynomial (fun i=>(A i).1) z := by
    rw [fiber,monicForm_map]
    rfl
  refine global_trace_of_simple_monic p hL closed (discrete_ball disc) pn (fun i=>(A i).1)
    (fun z hz=>(regular z hz).1) ?_ good ?_
  · intro z hz w isroot
    rw [←spec z] at isroot ⊢
    exact ((regular z hz).2.eval₂_derivative_ne_zero (RingHom.id ℂ) isroot)
  · exact start.mono (fun r h=>by simpa only [realValue,spec] using h)

theorem algebraic_trace_iff_global {a b L : ℝ} (p : PeriodicSupportProfile a b L) (hL : 0<L) :
    AlgebraicTrace p.k ↔ GlobalMeromorphicTrace p.k :=
  ⟨global_of_algebraic p hL,algebraic_of_global⟩

end ClosedSimilarity.AlgebraicContinuation
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open AlgebraicContinuation MeromorphicCurvature

theorem algebraic_curvature_circle_or_bernoulli (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (relation : AlgebraicTrace c.k) :
    (∃(K : ℝ) (O Z : ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have tr:=global_of_algebraic p c.period_pos (hk ▸ relation)
  exact c.meromorphic_curvature_circle_or_bernoulli a b vx vy law (hk ▸ tr)

/-- Coefficient-function version. A nonzero leading coefficient is allowed to
have zeros or poles anywhere, including on the real arclength axis. -/
theorem meromorphic_polynomial_curvature_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy : ℝ) (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {n : ℕ} (C : ℂ→ℂ) (A : Fin n→ℂ→ℂ)
    (mC : MeromorphicOn C univ) (mA : ∀i,MeromorphicOn (A i) univ)
    (nonzero : ∃z,AnalyticAt ℂ C z ∧ C z≠0) {s : ℝ}
    (seed : ∃ᶠ (t:ℝ) in 𝓝[≠] s,C (t:ℂ)*(c.k t:ℂ)^n+∑i,A i (t:ℂ)*(c.k t:ℂ)^(i:ℕ)=0) :
    (∃(K : ℝ) (O Z : ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  let D : Rep := ⟨C,mC⟩
  let H (i:Fin n) : Rep := ⟨A i,mA i⟩
  apply c.algebraic_curvature_circle_or_bernoulli a b vx vy law
  refine ⟨inputPolynomial D H,⟨n,?_⟩,s,?_⟩
  · rw [leading_input]
    exact nonzero
  · simpa only [input_value,D,H] using seed

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.algebraic_curvature_circle_or_bernoulli
#print axioms ClosedSimilarity.AlgebraicContinuation.algebraic_trace_iff_global
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.meromorphic_polynomial_curvature_circle_or_bernoulli
