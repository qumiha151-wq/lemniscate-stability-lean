import SolitonClassification.IntegralCurvatureRegularity
import SolitonClassification.AlgebraicWaveRigidity

noncomputable section
open Complex Filter
open scoped Topology BigOperators
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open MeromorphicCurvature

/-- A curvature integral over entire coefficient functions has only the circular
branch once meromorphic continuation outside a closed countable set is available. -/
theorem integral_curvature_circle_of_countable_trace (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (traceH : CountableExceptionalTrace c.k)
    (integral : EntireIntegralTrace c.k) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have gp:=(countable_exceptional_trace_iff_global p c.period_pos).mp (hk ▸ traceH)
  rw [hk] at gp
  obtain ⟨f,ent,rep⟩:=global_trace_integral_is_entire gp integral
  exact c.entire_arclength_curvature_circle a b vx vy law f ent rep

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.integral_curvature_circle_of_countable_trace

