import SolitonClassification.SixfoldTapeSegment
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def centerStep : ℚ := 1049026649588391/140000000000000000
theorem centerStep_valid : centerStep∈Icc 0 universalStepCap := by norm_num [centerStep,universalStepCap]
end ClosedSimilarity.AxisReturn.Sixfold.Tape
