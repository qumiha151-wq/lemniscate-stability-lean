import SolitonClassification.AlgebraicProfileClassification
import SolitonClassification.EllipticRotatingObstruction

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open AlgebraicContinuation MeromorphicCurvature

/-- Every rotating noncircular physical profile has curvature transcendental over
the global meromorphic functions, even when tested only on an accumulating real set. -/
theorem rotating_curvature_transcendental (c:ClosedUnitFrenetCurve) (a b vx vy:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (rot:b≠0) (varies:∃s t:ℝ,c.k s≠c.k t) : ¬AlgebraicTrace c.k := by
  intro rel
  rcases c.algebraic_curvature_circle_or_bernoulli a b vx vy law rel with cir|bern
  · obtain ⟨K,_,_,_,_,same,_⟩:=cir
    obtain ⟨s,t,distinct⟩:=varies
    exact distinct ((same s).trans (same t).symm)
  · exact rot bern.1

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.AlgebraicContinuation

theorem genuinely_rotating_curvature_transcendental {P:Seed} (ev:PrimitiveEvolution P) :
    ¬AlgebraicTrace P.I.k := by
  obtain ⟨c,_,_,hk,_,law⟩:=P.exists_frenet_data
  obtain ⟨t,hn⟩:=ev.negative_curvature
  have different : ∃s t:ℝ,c.k s≠c.k t := by
    refine ⟨0,t,?_⟩
    rw [hk]
    linarith only [ev.positive_curvature,hn]
  rw [←hk]
  exact c.rotating_curvature_transcendental 1 P.b 0 0 law (by linarith only [ev.rotation_range.1]) different

/-- A realized primitive, rotating, two-crossing free elastic flow has no algebraic
curvature germ over globally meromorphic coefficient functions. -/
theorem exists_transcendental_two_crossing_solution :
    ∃P:Seed,DoublePointEvolution P ∧ ¬AlgebraicTrace P.I.k := by
  obtain ⟨P,verified⟩:=exists_primitive_two_double_point_evolution
  exact ⟨P,verified,genuinely_rotating_curvature_transcendental verified.evolution⟩

#print axioms exists_transcendental_two_crossing_solution
end SolitonClassification.Rotating.IntegerTarget.Physical

