import SolitonClassification.SixfoldTapeBounds
import SolitonClassification.SixfoldBroadB000
import SolitonClassification.SixfoldBroadB012
import SolitonClassification.SixfoldBroadB066
import SolitonClassification.SixfoldBroadB120
import SolitonClassification.SixfoldBroadB174
import SolitonClassification.SixfoldBroadB228
import SolitonClassification.SixfoldBroadB282
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
set_option maxRecDepth 2000000
theorem broad_trajectory : Chain broadStep broadStart broadEnd (center 2+radius) := by
  convert! ((((((SixfoldBroadB000.block).join SixfoldBroadB012.block).join SixfoldBroadB066.block).join SixfoldBroadB120.block).join SixfoldBroadB174.block).join SixfoldBroadB228.block).join SixfoldBroadB282.block using 1
  norm_num [center,radius,broadStep,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.broad_trajectory
