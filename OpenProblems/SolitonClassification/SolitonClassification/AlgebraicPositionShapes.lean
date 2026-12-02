import SolitonClassification.AlgebraicTraceDerivative
import SolitonClassification.ProjectionCurvatureField
import SolitonClassification.MeromorphicProjectionGerm

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open AlgebraicContinuation

/-- Differentiate the observed position without enlarging the meromorphic
coefficient field. -/
theorem algebraic_projection_velocity_of_position (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (input : AlgebraicTrace (fun s => u*c.x s+v*c.y s)) :
    AlgebraicTrace (fun s => u*c.tx s+v*c.ty s) := by
  obtain ⟨U,t,lim,alg⟩ := input.exists_algebraic_germ
  apply algebraicTrace_of_field_germ lim
  rw [←c.deriv_projection_eq_velocity u v]
  exact derivative_algebraic_over_meromorphic U lim (c.projection_real_analytic a b vx vy u v law) alg

theorem curvature_algebraic_of_velocity_projection (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0 < u^2+v^2) (input : AlgebraicTrace (fun s => u*c.tx s+v*c.ty s)) :
    AlgebraicTrace c.k := by
  obtain ⟨U,t,lim,alg⟩ := input.exists_algebraic_germ
  have reg (x : ℝ) : AnalyticAt ℝ (fun s : ℝ => (↑(u*c.tx s+v*c.ty s):ℂ)) x := by
    rw [←c.deriv_projection_eq_velocity u v]
    exact (c.projection_real_analytic a b vx vy u v law x).deriv
  exact c.curvature_field_of_projection u v direction U lim reg alg
    (derivative_algebraic_over_meromorphic U lim reg alg)

/-- A nonzero real velocity projection satisfying a polynomial relation with
global meromorphic arclength coefficients on an accumulating real set
classifies the original physical closed immersion. -/
theorem algebraic_velocity_projection_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0 < u^2+v^2) (input : AlgebraicTrace (fun s => u*c.tx s+v*c.ty s)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  exact c.algebraic_curvature_circle_or_bernoulli a b vx vy law
    (c.curvature_algebraic_of_velocity_projection a b vx vy u v law direction input)

/-- A single nonzero Euclidean position projection, in arbitrary real
direction, need only satisfy the algebraic relation along a sequence tending
to one finite arclength. The projection can be multivalued in complex time. -/
theorem algebraic_position_projection_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0 < u^2+v^2) (input : AlgebraicTrace (fun s => u*c.x s+v*c.y s)) :
    (∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  exact c.algebraic_velocity_projection_circle_or_bernoulli a b vx vy u v law direction
    (c.algebraic_projection_velocity_of_position a b vx vy u v law input)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.algebraic_velocity_projection_circle_or_bernoulli
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.algebraic_position_projection_circle_or_bernoulli
