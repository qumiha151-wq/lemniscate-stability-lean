import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide384
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature384
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv384 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b384 ZeroWide384.b385 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell384.state (by decide +kernel) (by decide +kernel)
private theorem curv385 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b385 ZeroWide384.b386 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell385.state (by decide +kernel) (by decide +kernel)
private theorem curv386 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b386 ZeroWide384.b387 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell386.state (by decide +kernel) (by decide +kernel)
private theorem curv387 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b387 ZeroWide384.b388 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell387.state (by decide +kernel) (by decide +kernel)
private theorem curv388 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b388 ZeroWide384.b389 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell388.state (by decide +kernel) (by decide +kernel)
private theorem curv389 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b389 ZeroWide384.b390 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell389.state (by decide +kernel) (by decide +kernel)
private theorem curv390 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b390 ZeroWide384.b391 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell390.state (by decide +kernel) (by decide +kernel)
private theorem curv391 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b391 ZeroWide384.b392 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell391.state (by decide +kernel) (by decide +kernel)
private theorem curv392 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b392 ZeroWide384.b393 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell392.state (by decide +kernel) (by decide +kernel)
private theorem curv393 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b393 ZeroWide384.b394 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell393.state (by decide +kernel) (by decide +kernel)
private theorem curv394 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b394 ZeroWide384.b395 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell394.state (by decide +kernel) (by decide +kernel)
private theorem curv395 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b395 ZeroWide384.b396 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell395.state (by decide +kernel) (by decide +kernel)
private theorem curv396 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b396 ZeroWide384.b397 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell396.state (by decide +kernel) (by decide +kernel)
private theorem curv397 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b397 ZeroWide384.b398 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell397.state (by decide +kernel) (by decide +kernel)
private theorem curv398 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b398 ZeroWide384.b399 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell398.state (by decide +kernel) (by decide +kernel)
private theorem curv399 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b399 ZeroWide384.b400 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell399.state (by decide +kernel) (by decide +kernel)
private theorem curv400 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b400 ZeroWide384.b401 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell400.state (by decide +kernel) (by decide +kernel)
private theorem curv401 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b401 ZeroWide384.b402 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell401.state (by decide +kernel) (by decide +kernel)
private theorem curv402 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b402 ZeroWide384.b403 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell402.state (by decide +kernel) (by decide +kernel)
private theorem curv403 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b403 ZeroWide384.b404 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell403.state (by decide +kernel) (by decide +kernel)
private theorem curv404 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b404 ZeroWide384.b405 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell404.state (by decide +kernel) (by decide +kernel)
private theorem curv405 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b405 ZeroWide384.b406 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell405.state (by decide +kernel) (by decide +kernel)
private theorem curv406 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b406 ZeroWide384.b407 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell406.state (by decide +kernel) (by decide +kernel)
private theorem curv407 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b407 ZeroWide384.b408 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell407.state (by decide +kernel) (by decide +kernel)
private theorem curv408 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b408 ZeroWide384.b409 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell408.state (by decide +kernel) (by decide +kernel)
private theorem curv409 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b409 ZeroWide384.b410 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell409.state (by decide +kernel) (by decide +kernel)
private theorem curv410 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b410 ZeroWide384.b411 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell410.state (by decide +kernel) (by decide +kernel)
private theorem curv411 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b411 ZeroWide384.b412 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell411.state (by decide +kernel) (by decide +kernel)
private theorem curv412 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b412 ZeroWide384.b413 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell412.state (by decide +kernel) (by decide +kernel)
private theorem curv413 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b413 ZeroWide384.b414 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell413.state (by decide +kernel) (by decide +kernel)
private theorem curv414 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b414 ZeroWide384.b415 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell414.state (by decide +kernel) (by decide +kernel)
private theorem curv415 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b415 ZeroWide384.b416 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide384.cell415.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide384.b384 ZeroWide384.b416 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv384).join curv385).join curv386).join curv387).join curv388).join curv389).join curv390).join curv391).join curv392).join curv393).join curv394).join curv395).join curv396).join curv397).join curv398).join curv399).join curv400).join curv401).join curv402).join curv403).join curv404).join curv405).join curv406).join curv407).join curv408).join curv409).join curv410).join curv411).join curv412).join curv413).join curv414).join curv415 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature384
