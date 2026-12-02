import SolitonClassification.SixfoldTapeBounds
import SolitonClassification.SixfoldCenterB000
import SolitonClassification.SixfoldCenterB012
import SolitonClassification.SixfoldCenterB066
import SolitonClassification.SixfoldCenterB120
import SolitonClassification.SixfoldCenterB174
import SolitonClassification.SixfoldCenterB228
import SolitonClassification.SixfoldCenterB282
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
set_option maxRecDepth 2000000
theorem center_trajectory : Chain centerStep centerStart centerEnd (center 2) := by
  convert! ((((((SixfoldCenterB000.block).join SixfoldCenterB012.block).join SixfoldCenterB066.block).join SixfoldCenterB120.block).join SixfoldCenterB174.block).join SixfoldCenterB228.block).join SixfoldCenterB282.block using 1
  norm_num [center,radius,centerStep,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.center_trajectory
