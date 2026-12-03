import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide448
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature448
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv448 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b448 ZeroWide448.b449 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell448.state (by decide +kernel) (by decide +kernel)
private theorem curv449 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b449 ZeroWide448.b450 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell449.state (by decide +kernel) (by decide +kernel)
private theorem curv450 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b450 ZeroWide448.b451 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell450.state (by decide +kernel) (by decide +kernel)
private theorem curv451 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b451 ZeroWide448.b452 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell451.state (by decide +kernel) (by decide +kernel)
private theorem curv452 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b452 ZeroWide448.b453 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell452.state (by decide +kernel) (by decide +kernel)
private theorem curv453 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b453 ZeroWide448.b454 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell453.state (by decide +kernel) (by decide +kernel)
private theorem curv454 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b454 ZeroWide448.b455 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell454.state (by decide +kernel) (by decide +kernel)
private theorem curv455 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b455 ZeroWide448.b456 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell455.state (by decide +kernel) (by decide +kernel)
private theorem curv456 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b456 ZeroWide448.b457 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell456.state (by decide +kernel) (by decide +kernel)
private theorem curv457 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b457 ZeroWide448.b458 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell457.state (by decide +kernel) (by decide +kernel)
private theorem curv458 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b458 ZeroWide448.b459 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell458.state (by decide +kernel) (by decide +kernel)
private theorem curv459 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b459 ZeroWide448.b460 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell459.state (by decide +kernel) (by decide +kernel)
private theorem curv460 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b460 ZeroWide448.b461 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell460.state (by decide +kernel) (by decide +kernel)
private theorem curv461 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b461 ZeroWide448.b462 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell461.state (by decide +kernel) (by decide +kernel)
private theorem curv462 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b462 ZeroWide448.b463 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell462.state (by decide +kernel) (by decide +kernel)
private theorem curv463 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b463 ZeroWide448.b464 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell463.state (by decide +kernel) (by decide +kernel)
private theorem curv464 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b464 ZeroWide448.b465 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell464.state (by decide +kernel) (by decide +kernel)
private theorem curv465 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b465 ZeroWide448.b466 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell465.state (by decide +kernel) (by decide +kernel)
private theorem curv466 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b466 ZeroWide448.b467 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell466.state (by decide +kernel) (by decide +kernel)
private theorem curv467 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b467 ZeroWide448.b468 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell467.state (by decide +kernel) (by decide +kernel)
private theorem curv468 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b468 ZeroWide448.b469 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell468.state (by decide +kernel) (by decide +kernel)
private theorem curv469 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b469 ZeroWide448.b470 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell469.state (by decide +kernel) (by decide +kernel)
private theorem curv470 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b470 ZeroWide448.b471 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell470.state (by decide +kernel) (by decide +kernel)
private theorem curv471 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b471 ZeroWide448.b472 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell471.state (by decide +kernel) (by decide +kernel)
private theorem curv472 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b472 ZeroWide448.b473 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell472.state (by decide +kernel) (by decide +kernel)
private theorem curv473 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b473 ZeroWide448.b474 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell473.state (by decide +kernel) (by decide +kernel)
private theorem curv474 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b474 ZeroWide448.b475 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell474.state (by decide +kernel) (by decide +kernel)
private theorem curv475 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b475 ZeroWide448.b476 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell475.state (by decide +kernel) (by decide +kernel)
private theorem curv476 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b476 ZeroWide448.b477 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell476.state (by decide +kernel) (by decide +kernel)
private theorem curv477 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b477 ZeroWide448.b478 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell477.state (by decide +kernel) (by decide +kernel)
private theorem curv478 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b478 ZeroWide448.b479 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell478.state (by decide +kernel) (by decide +kernel)
private theorem curv479 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b479 ZeroWide448.b480 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide448.cell479.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide448.b448 ZeroWide448.b480 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv448).join curv449).join curv450).join curv451).join curv452).join curv453).join curv454).join curv455).join curv456).join curv457).join curv458).join curv459).join curv460).join curv461).join curv462).join curv463).join curv464).join curv465).join curv466).join curv467).join curv468).join curv469).join curv470).join curv471).join curv472).join curv473).join curv474).join curv475).join curv476).join curv477).join curv478).join curv479 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature448
