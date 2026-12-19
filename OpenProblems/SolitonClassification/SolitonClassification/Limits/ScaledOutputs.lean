import SolitonClassification.Limits.StressCoordinates

/-! # Physical length, angle and stress ratio are values of the smooth observables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Fitted
variable {p : Profile} {g : p.slow.Chart} {r : ArcData} (a : Fitted g r)
include a

theorem parameter_bound : r.e*p.H≤4*√2 := by
  have i := mul_le_mul_of_nonneg_left (show (1:ℝ)/4≤relativeScale g^2 by
    nlinarith [a.scale_lower]) (mul_pos r.ep p.Hp).le
  rw [a.peak_size] at i
  linarith

theorem length {v : ℝ} (b : p.Runs g v 1) : v=relativeScale g*duration r.e r.z := by
  have t := a.period b
  rw [ArcData.length,a.amplitude,mul_assoc] at t
  exact mul_left_cancel₀ p.Ap.ne' t

theorem readings {v : ℝ} (b : p.Runs g v 1) :
    p.H*v=√2*cycle*avg (slowTime r.z)/relativeScale g ∧
    p.H*p.totalTurn v=√2*cycle*avg (spinRate r.z)/relativeScale g^2 := by
  have i := rel_pos g
  rw [a.turn b,a.length b,ArcData.turn,duration,angle,←a.peak_size]
  constructor <;> field_simp

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.parameter_bound
#print axioms ClosedSimilarity.Limits.Branch.Fitted.readings
