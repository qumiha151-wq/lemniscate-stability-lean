import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide512
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature512
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv512 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b512 ZeroWide512.b513 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell512.state (by decide +kernel) (by decide +kernel)
private theorem curv513 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b513 ZeroWide512.b514 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell513.state (by decide +kernel) (by decide +kernel)
private theorem curv514 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b514 ZeroWide512.b515 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell514.state (by decide +kernel) (by decide +kernel)
private theorem curv515 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b515 ZeroWide512.b516 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell515.state (by decide +kernel) (by decide +kernel)
private theorem curv516 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b516 ZeroWide512.b517 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell516.state (by decide +kernel) (by decide +kernel)
private theorem curv517 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b517 ZeroWide512.b518 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell517.state (by decide +kernel) (by decide +kernel)
private theorem curv518 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b518 ZeroWide512.b519 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell518.state (by decide +kernel) (by decide +kernel)
private theorem curv519 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b519 ZeroWide512.b520 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell519.state (by decide +kernel) (by decide +kernel)
private theorem curv520 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b520 ZeroWide512.b521 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell520.state (by decide +kernel) (by decide +kernel)
private theorem curv521 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b521 ZeroWide512.b522 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell521.state (by decide +kernel) (by decide +kernel)
private theorem curv522 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b522 ZeroWide512.b523 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell522.state (by decide +kernel) (by decide +kernel)
private theorem curv523 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b523 ZeroWide512.b524 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell523.state (by decide +kernel) (by decide +kernel)
private theorem curv524 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b524 ZeroWide512.b525 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell524.state (by decide +kernel) (by decide +kernel)
private theorem curv525 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b525 ZeroWide512.b526 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell525.state (by decide +kernel) (by decide +kernel)
private theorem curv526 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b526 ZeroWide512.b527 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell526.state (by decide +kernel) (by decide +kernel)
private theorem curv527 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b527 ZeroWide512.b528 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell527.state (by decide +kernel) (by decide +kernel)
private theorem curv528 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b528 ZeroWide512.b529 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell528.state (by decide +kernel) (by decide +kernel)
private theorem curv529 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b529 ZeroWide512.b530 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell529.state (by decide +kernel) (by decide +kernel)
private theorem curv530 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b530 ZeroWide512.b531 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell530.state (by decide +kernel) (by decide +kernel)
private theorem curv531 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b531 ZeroWide512.b532 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell531.state (by decide +kernel) (by decide +kernel)
private theorem curv532 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b532 ZeroWide512.b533 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell532.state (by decide +kernel) (by decide +kernel)
private theorem curv533 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b533 ZeroWide512.b534 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell533.state (by decide +kernel) (by decide +kernel)
private theorem curv534 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b534 ZeroWide512.b535 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell534.state (by decide +kernel) (by decide +kernel)
private theorem curv535 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b535 ZeroWide512.b536 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell535.state (by decide +kernel) (by decide +kernel)
private theorem curv536 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b536 ZeroWide512.b537 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell536.state (by decide +kernel) (by decide +kernel)
private theorem curv537 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b537 ZeroWide512.b538 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell537.state (by decide +kernel) (by decide +kernel)
private theorem curv538 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b538 ZeroWide512.b539 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell538.state (by decide +kernel) (by decide +kernel)
private theorem curv539 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b539 ZeroWide512.b540 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell539.state (by decide +kernel) (by decide +kernel)
private theorem curv540 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b540 ZeroWide512.b541 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell540.state (by decide +kernel) (by decide +kernel)
private theorem curv541 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b541 ZeroWide512.b542 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell541.state (by decide +kernel) (by decide +kernel)
private theorem curv542 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b542 ZeroWide512.b543 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell542.state (by decide +kernel) (by decide +kernel)
private theorem curv543 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b543 ZeroWide512.b544 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide512.cell543.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide512.b512 ZeroWide512.b544 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv512).join curv513).join curv514).join curv515).join curv516).join curv517).join curv518).join curv519).join curv520).join curv521).join curv522).join curv523).join curv524).join curv525).join curv526).join curv527).join curv528).join curv529).join curv530).join curv531).join curv532).join curv533).join curv534).join curv535).join curv536).join curv537).join curv538).join curv539).join curv540).join curv541).join curv542).join curv543 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature512
