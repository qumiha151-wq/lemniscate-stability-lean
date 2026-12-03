import SolitonClassification.ZeroAngleRegular
import SolitonClassification.ZeroCenter000
import SolitonClassification.ZeroCenter072
import SolitonClassification.ZeroCenter144
import SolitonClassification.ZeroCenter216
import SolitonClassification.ZeroCenter288
import SolitonClassification.ZeroCenter360
import SolitonClassification.ZeroCenter432
import SolitonClassification.ZeroCenter504
import SolitonClassification.ZeroWide000
import SolitonClassification.ZeroWide032
import SolitonClassification.ZeroWide064
import SolitonClassification.ZeroWide096
import SolitonClassification.ZeroWide128
import SolitonClassification.ZeroWide160
import SolitonClassification.ZeroWide192
import SolitonClassification.ZeroWide224
import SolitonClassification.ZeroWide256
import SolitonClassification.ZeroWide288
import SolitonClassification.ZeroWide320
import SolitonClassification.ZeroWide352
import SolitonClassification.ZeroWide384
import SolitonClassification.ZeroWide416
import SolitonClassification.ZeroWide448
import SolitonClassification.ZeroWide480
import SolitonClassification.ZeroWide512
import SolitonClassification.ZeroWide544
namespace ClosedSimilarity.AxisReturn.ZeroAngle
noncomputable section
open Sixfold.Tape
open Metric
set_option maxRecDepth 2000000
set_option backward.isDefEq.respectTransparency false
theorem center_track : Chain centerTick fixed0 centerEnd (center 2) := by
  convert! (((((((ZeroCenter000.block).join ZeroCenter072.block).join ZeroCenter144.block).join ZeroCenter216.block).join ZeroCenter288.block).join ZeroCenter360.block).join ZeroCenter432.block).join ZeroCenter504.block using 1
  norm_num [centerTick,center,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem wide_track : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration := by
  convert! (((((((((((((((((ZeroWide000.block).join ZeroWide032.block).join ZeroWide064.block).join ZeroWide096.block).join ZeroWide128.block).join ZeroWide160.block).join ZeroWide192.block).join ZeroWide224.block).join ZeroWide256.block).join ZeroWide288.block).join ZeroWide320.block).join ZeroWide352.block).join ZeroWide384.block).join ZeroWide416.block).join ZeroWide448.block).join ZeroWide480.block).join ZeroWide512.block).join ZeroWide544.block using 1
  unfold fixedDuration;ring
theorem all_small_angles : AllReturns := of_two_tracks center_track wide_track
theorem regular_on_box {u : Triple} (hu : u∈closedBall center radius) : Function.Bijective (shotJacobian u) := track_regular wide_track hu
#print axioms all_small_angles
#print axioms regular_on_box
end
end ClosedSimilarity.AxisReturn.ZeroAngle
