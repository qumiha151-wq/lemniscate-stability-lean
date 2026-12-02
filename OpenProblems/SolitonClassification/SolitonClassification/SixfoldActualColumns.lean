import SolitonClassification.SixfoldMovingTrace
import SolitonClassification.SixfoldFinalClock
import SolitonClassification.SixfoldTimeColumn
import SolitonClassification.SixfoldFinalVariationBoxes
import SolitonClassification.SixfoldColumnsB000
import SolitonClassification.SixfoldColumnsB012
import SolitonClassification.SixfoldColumnsB066
import SolitonClassification.SixfoldColumnsB120
import SolitonClassification.SixfoldColumnsB174
import SolitonClassification.SixfoldColumnsB228
import SolitonClassification.SixfoldColumnsB282
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Rotating.UniversalMajorant
open SolitonClassification.Reflected (Box BoxContains mesh boxFn Flow boxSmall)
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
theorem d_prefix : ColumnChain broadStep broadStart SixfoldBroadB282.b335 SixfoldColumnsB000.d0 SixfoldColumnsB282.d335 (335*(broadStep:ℝ)) := by
  convert! ((((((SixfoldColumnsB000.dBlock).join SixfoldColumnsB012.dBlock).join SixfoldColumnsB066.dBlock).join SixfoldColumnsB120.dBlock).join SixfoldColumnsB174.dBlock).join SixfoldColumnsB228.dBlock).join SixfoldColumnsB282.dBlock using 1
  ring
theorem k_prefix : ColumnChain broadStep broadStart SixfoldBroadB282.b335 SixfoldColumnsB000.k0 SixfoldColumnsB282.k335 (335*(broadStep:ℝ)) := by
  convert! ((((((SixfoldColumnsB000.kBlock).join SixfoldColumnsB012.kBlock).join SixfoldColumnsB066.kBlock).join SixfoldColumnsB120.kBlock).join SixfoldColumnsB174.kBlock).join SixfoldColumnsB228.kBlock).join SixfoldColumnsB282.kBlock using 1
  ring
theorem d_at_actual_endpoint {u : Triple} (hu : u∈box) : BoxContains dFinal (column u (basis 0) (u 2)) :=
  d_endpoint_of_prefix d_prefix hu
theorem k_at_actual_endpoint {u : Triple} (hu : u∈box) : BoxContains kFinal (column u (basis 1) (u 2)) :=
  k_endpoint_of_prefix k_prefix hu
end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.d_at_actual_endpoint
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.k_at_actual_endpoint
