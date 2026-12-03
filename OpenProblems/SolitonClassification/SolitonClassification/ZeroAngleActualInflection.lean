import SolitonClassification.ZeroAngleAssembly
import SolitonClassification.ZeroCurvature000
import SolitonClassification.ZeroCurvature032
import SolitonClassification.ZeroCurvature064
import SolitonClassification.ZeroCurvature096
import SolitonClassification.ZeroCurvature128
import SolitonClassification.ZeroCurvature160
import SolitonClassification.ZeroCurvature192
import SolitonClassification.ZeroCurvature224
import SolitonClassification.ZeroCurvature256
import SolitonClassification.ZeroCurvature288
import SolitonClassification.ZeroCurvature320
import SolitonClassification.ZeroCurvature352
import SolitonClassification.ZeroCurvature384
import SolitonClassification.ZeroCurvature416
import SolitonClassification.ZeroCurvature448
import SolitonClassification.ZeroCurvature480
import SolitonClassification.ZeroCurvature512
import SolitonClassification.ZeroCurvature544
namespace ClosedSimilarity.AxisReturn.ZeroAngle
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem range0 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b0 ZeroWide224.b256 (256*(wideTick:ℝ)) := by
  convert! (((((((ZeroCurvature000.block).join ZeroCurvature032.block).join ZeroCurvature064.block).join ZeroCurvature096.block).join ZeroCurvature128.block).join ZeroCurvature160.block).join ZeroCurvature192.block).join ZeroCurvature224.block using 1
  ring
private theorem range256 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b256 ZeroWide288.b320 (64*(wideTick:ℝ)) := by
  convert! (ZeroCurvature256.block).join ZeroCurvature288.block using 1
  ring
private theorem range320 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b320 ZeroCurvature544.finalFixed (236*(wideTick:ℝ)) := by
  convert! (((((((ZeroCurvature320.block).join ZeroCurvature352.block).join ZeroCurvature384.block).join ZeroCurvature416.block).join ZeroCurvature448.block).join ZeroCurvature480.block).join ZeroCurvature512.block).join ZeroCurvature544.block using 1
  ring
theorem half_inflection {u : Triple} (hu : u∈closedBall center radius) :
    ∃t∈Ioo 0 (u 2),rotatingK (seed u) t=0 ∧ deriv (rotatingK (seed u)) t<0 ∧
      ∀s∈Icc 0 (u 2),rotatingK (seed u) s=0 → s=t := by
  apply HalfArc.half_inflection_of_three_chains (initial_wide hu) range0 range256 range320
  · norm_num [wideTick]
  · norm_num [wideTick]
  · have b := (residual_time hu).1.1;norm_num [fixedDuration,wideTick] at b ⊢;linarith
  · have b := (residual_time hu).2.2;norm_num [fixedDuration,wideTick] at b ⊢;linarith
#print axioms half_inflection
end
end ClosedSimilarity.AxisReturn.ZeroAngle
