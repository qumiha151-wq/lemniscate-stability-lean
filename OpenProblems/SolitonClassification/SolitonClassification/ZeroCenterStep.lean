import SolitonClassification.AxisSharedSeries
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
open Sixfold.Tape
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def centerTick : ℚ := (78042782389257/10000000000000000:ℚ)
theorem centerTick_valid : centerTick∈Icc 0 universalStepCap := by norm_num [centerTick,universalStepCap]
end ClosedSimilarity.AxisReturn.ZeroAngle
