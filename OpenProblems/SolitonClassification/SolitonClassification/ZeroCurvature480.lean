import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide480
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature480
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv480 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b480 ZeroWide480.b481 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell480.state (by decide +kernel) (by decide +kernel)
private theorem curv481 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b481 ZeroWide480.b482 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell481.state (by decide +kernel) (by decide +kernel)
private theorem curv482 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b482 ZeroWide480.b483 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell482.state (by decide +kernel) (by decide +kernel)
private theorem curv483 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b483 ZeroWide480.b484 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell483.state (by decide +kernel) (by decide +kernel)
private theorem curv484 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b484 ZeroWide480.b485 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell484.state (by decide +kernel) (by decide +kernel)
private theorem curv485 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b485 ZeroWide480.b486 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell485.state (by decide +kernel) (by decide +kernel)
private theorem curv486 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b486 ZeroWide480.b487 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell486.state (by decide +kernel) (by decide +kernel)
private theorem curv487 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b487 ZeroWide480.b488 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell487.state (by decide +kernel) (by decide +kernel)
private theorem curv488 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b488 ZeroWide480.b489 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell488.state (by decide +kernel) (by decide +kernel)
private theorem curv489 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b489 ZeroWide480.b490 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell489.state (by decide +kernel) (by decide +kernel)
private theorem curv490 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b490 ZeroWide480.b491 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell490.state (by decide +kernel) (by decide +kernel)
private theorem curv491 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b491 ZeroWide480.b492 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell491.state (by decide +kernel) (by decide +kernel)
private theorem curv492 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b492 ZeroWide480.b493 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell492.state (by decide +kernel) (by decide +kernel)
private theorem curv493 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b493 ZeroWide480.b494 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell493.state (by decide +kernel) (by decide +kernel)
private theorem curv494 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b494 ZeroWide480.b495 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell494.state (by decide +kernel) (by decide +kernel)
private theorem curv495 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b495 ZeroWide480.b496 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell495.state (by decide +kernel) (by decide +kernel)
private theorem curv496 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b496 ZeroWide480.b497 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell496.state (by decide +kernel) (by decide +kernel)
private theorem curv497 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b497 ZeroWide480.b498 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell497.state (by decide +kernel) (by decide +kernel)
private theorem curv498 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b498 ZeroWide480.b499 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell498.state (by decide +kernel) (by decide +kernel)
private theorem curv499 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b499 ZeroWide480.b500 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell499.state (by decide +kernel) (by decide +kernel)
private theorem curv500 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b500 ZeroWide480.b501 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell500.state (by decide +kernel) (by decide +kernel)
private theorem curv501 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b501 ZeroWide480.b502 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell501.state (by decide +kernel) (by decide +kernel)
private theorem curv502 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b502 ZeroWide480.b503 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell502.state (by decide +kernel) (by decide +kernel)
private theorem curv503 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b503 ZeroWide480.b504 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell503.state (by decide +kernel) (by decide +kernel)
private theorem curv504 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b504 ZeroWide480.b505 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell504.state (by decide +kernel) (by decide +kernel)
private theorem curv505 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b505 ZeroWide480.b506 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell505.state (by decide +kernel) (by decide +kernel)
private theorem curv506 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b506 ZeroWide480.b507 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell506.state (by decide +kernel) (by decide +kernel)
private theorem curv507 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b507 ZeroWide480.b508 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell507.state (by decide +kernel) (by decide +kernel)
private theorem curv508 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b508 ZeroWide480.b509 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell508.state (by decide +kernel) (by decide +kernel)
private theorem curv509 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b509 ZeroWide480.b510 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell509.state (by decide +kernel) (by decide +kernel)
private theorem curv510 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b510 ZeroWide480.b511 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell510.state (by decide +kernel) (by decide +kernel)
private theorem curv511 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b511 ZeroWide480.b512 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide480.cell511.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide480.b480 ZeroWide480.b512 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv480).join curv481).join curv482).join curv483).join curv484).join curv485).join curv486).join curv487).join curv488).join curv489).join curv490).join curv491).join curv492).join curv493).join curv494).join curv495).join curv496).join curv497).join curv498).join curv499).join curv500).join curv501).join curv502).join curv503).join curv504).join curv505).join curv506).join curv507).join curv508).join curv509).join curv510).join curv511 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature480
