import SolitonClassification.Limits.LoadCoordinates

/-! # Uniform bounds and return of the slow variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem load_sq {x : ℝ} (i : 0<p.slow.w x) :
    p.along x^2+p.across x^2=p.tangential x^2+p.slow.F x^2 := by
  rw [along,across]
  linear_combination (p.tangential x^2+p.slow.F x^2)*p.slow.angle_sum i

theorem load_bounds {x : ℝ} (i : 0<p.slow.w x) :
    |p.along x|≤2*universal ∧ |p.across x|≤2*universal := by
  have u := sq_le_sq.mpr ((p.tangential_bound x).trans (le_abs_self _))
  have v := sq_le_sq.mpr ((p.sized.force x).trans (le_abs_self _))
  have w := p.load_sq i
  have r := universal_large
  constructor
  · nlinarith [sq_abs (p.along x),sq_nonneg (p.across x)]
  nlinarith [sq_abs (p.across x),sq_nonneg (p.along x)]

theorem along_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.along u := by
  intro t
  simp only [along,Motion.cosine,p.m_period j t,p.tg_period j t,p.v_period j t,p.force_period j t]

theorem across_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.across u := by
  intro t
  simp only [across,Motion.cosine,p.m_period j t,p.tg_period j t,p.v_period j t,p.force_period j t]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.load_bounds
#print axioms ClosedSimilarity.Limits.Profile.across_period
