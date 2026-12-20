import SolitonClassification.Transverse.PeakDirection

/-! # Explicit square-root law for the return segment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem shape_formula (u : ℝ) : Series.shape (incomingConstant/√2) u =
    -3 * γ * incomingConstant * √(waveHeight (u*center)) := by
  unfold Series.shape density
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem shape_positive : 0 < Series.shape (incomingConstant/√2) 1 := by
  rw [shape_formula,one_mul,height_mid]
  have g := γ_pos
  have t := top_pos
  have c : 0 < -incomingConstant := by linarith [incoming_bound]
  rw [show (-3:ℝ)*γ*incomingConstant=3*γ*(-incomingConstant) by ring]
  positivity

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.shape_formula
#print axioms ClosedSimilarity.Limits.Ray.shape_positive
