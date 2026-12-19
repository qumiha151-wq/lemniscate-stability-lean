import SolitonClassification.Limits.MomentCoordinates

/-! # The oscillatory phase factors cost at most one in uniform norm -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

def M₀ := lift mW
def V₀ := lift vW
def U := lift (mW^2)

theorem wave_unit (f : Wave) (p : ∀ t, |atPhase f t|≤1) : ‖f‖≤1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  obtain ⟨x,_,rfl⟩ := representative t
  exact p x

theorem small_m : ‖mW‖≤1 := by
  apply wave_unit
  intro t
  rw [at_m]
  have i := oval (t+crest)
  rw [abs_le]
  have m : M (t+crest)^2≤1 := by nlinarith [sq_nonneg (V (t+crest))]
  constructor <;> nlinarith

theorem small_v : ‖vW‖≤1 := by
  apply wave_unit
  intro t
  rw [at_v]
  have i := oval (t+crest)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (M (t+crest)^2)]

theorem small_u : ‖mW^2‖≤1 := by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_one₀ small_m (norm_nonneg _) small_m)

namespace Frame
variable (d : Frame)

theorem cost_M : d.Cost M₀ 0 1 := (d.cost_phase _).mono le_rfl small_m
theorem cost_V : d.Cost V₀ 0 1 := (d.cost_phase _).mono le_rfl small_v
theorem cost_U : d.Cost U 0 1 := (d.cost_phase _).mono le_rfl small_u

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.small_m
#print axioms ClosedSimilarity.Limits.Exponential.small_v
#print axioms ClosedSimilarity.Limits.Exponential.small_u
