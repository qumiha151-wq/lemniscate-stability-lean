import SolitonClassification.ZeroBernoulliLength
import SolitonClassification.ZeroBernoulliPosition

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open Real Set Metric SolitonClassification.Rotating BernoulliGeometry
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false
variable (C : Chain centerTick fixed0 centerEnd (center 2))
variable (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
include C J

theorem identified_parameters {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    u 0=d ∧ u 1=3/d ∧ u 2=d*(arc (3*π/2)-arc (π/2)) := by
  have e := exact_zero_parameters C J hu hz
  have hp : parameters (u 2)∈closedBall center radius := by rw [←e];exact hu
  have stat : residual 0 (parameters (u 2))=0 := by rw [←e];exact hz
  exact ⟨congrFun e 0,congrFun e 1,exact_half_length hp stat⟩

theorem identified_cartesian {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) (s : ℝ) :
    (rotatingX (seed u) s:ℂ)+(rotatingY (seed u) s:ℂ)*Complex.I=
      -Complex.I*(d:ℂ)*beta (phaseAngle s) := by
  have e:=exact_zero_parameters C J hu hz
  exact (congrArg (fun w=>(rotatingX (seed w) s:ℂ)+(rotatingY (seed w) s:ℂ)*Complex.I) e).trans
    (position_formula _ _)

theorem identified_max_radius {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    (∀s,rotatingX (seed u) s^2+rotatingY (seed u) s^2≤d^2) ∧
      (rotatingX (seed u) 0)^2+(rotatingY (seed u) 0)^2=d^2 := by
  have e:=exact_zero_parameters C J hu hz
  generalize hL : u 2=L at e
  rw [e]
  exact sup_radius L

#print axioms identified_cartesian
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
