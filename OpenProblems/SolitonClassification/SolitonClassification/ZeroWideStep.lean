import SolitonClassification.AxisSharedSeries
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
open Sixfold.Tape
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def wideTick : ℚ := (43391939596317517/5560000000000000000:ℚ)
theorem wideTick_valid : wideTick∈Icc 0 universalStepCap := by norm_num [wideTick,universalStepCap]
end ClosedSimilarity.AxisReturn.ZeroAngle
