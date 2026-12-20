import SolitonClassification.Counting.TurnTime

/-! # Read the averaged position through its stress angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

def ovalPosition (σ t T : ℝ) := draw (modelEnd σ t T 0)

theorem position_components {σ : ℝ} (s : Sign σ) (t T : ℝ) :
    (ovalPosition σ t T).re=(Selected.amplitude t+major t)*
      (√(width t T)*sin (Reflection.bearing t T)) ∧
    (ovalPosition σ t T).im=σ*(Selected.amplitude t-major t)*
      (√(width t T)*cos (Reflection.bearing t T)) := by
  have e := Real.sin_sq_add_cos_sq (Reflection.bearing t T)
  rcases s with rfl|rfl <;>
    simp [ovalPosition,draw,modelEnd,spinModel,modelPath,ellipsePoint,abscissa,ordinate,
      Selected.x,Selected.y,spin_eq,sin_two_mul,cos_two_mul,-Complex.ofReal_cos,-Complex.ofReal_sin,pow_two]
  all_goals
    constructor
    · ring
    · first
      | linear_combination 2*Selected.amplitude t*√(width t T)*cos (Reflection.bearing t T)*e
      | linear_combination -2*Selected.amplitude t*√(width t T)*cos (Reflection.bearing t T)*e

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.position_components
