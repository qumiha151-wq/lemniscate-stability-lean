import SolitonClassification.SixfoldTapeSegment
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def broadStep : ℚ := 100706710948376161/13440000000000000000
theorem broadStep_valid : broadStep∈Icc 0 universalStepCap := by norm_num [broadStep,universalStepCap]
end ClosedSimilarity.AxisReturn.Sixfold.Tape
