import SolitonClassification.ZeroBernoulliConclusions
import SolitonClassification.ZeroAngleActualReturns

/-! The zero target picks the classical lemniscate in the unoriented physical plane. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Real Set Metric SolitonClassification.Rotating
open BernoulliGeometry
set_option backward.isDefEq.respectTransparency false

theorem zero_exact {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    u 0=Bernoulli.d ∧ u 1=3/Bernoulli.d ∧
      u 2=Bernoulli.d*(arc (3*π/2)-arc (π/2)) :=
  Bernoulli.identified_parameters center_track wide_track hu hz

theorem zero_cartesian {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) (s : ℝ) :
    (rotatingX (seed u) s:ℂ)+(rotatingY (seed u) s:ℂ)*Complex.I=
      -Complex.I*(Bernoulli.d:ℂ)*beta (Bernoulli.phaseAngle s) :=
  Bernoulli.identified_cartesian center_track wide_track hu hz s

theorem zero_max_radius {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    (∀s,rotatingX (seed u) s^2+rotatingY (seed u) s^2≤Bernoulli.d^2) ∧
      (rotatingX (seed u) 0)^2+(rotatingY (seed u) 0)^2=Bernoulli.d^2 :=
  Bernoulli.identified_max_radius center_track wide_track hu hz

#print axioms zero_exact
#print axioms zero_cartesian
#print axioms zero_max_radius
end ClosedSimilarity.AxisReturn.ZeroAngle
