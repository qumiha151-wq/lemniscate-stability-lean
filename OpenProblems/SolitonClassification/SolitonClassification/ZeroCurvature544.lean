import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide544
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature544
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
def finalFixed : Box := ⟨#[⟨-18128252382599386696640875442,135475538374609128610307282⟩,⟨25251395566542827742448,40709242291530784727985077⟩,⟨16548754594013555107389215828,156483298762829103650502475⟩,⟨-305175781233848255490158,191291013485428343633591400⟩,⟨0,556000001112⟩,⟨-276615179223193088906229,69608501009501532364331862⟩],rfl⟩
theorem lastFixed : Chain wideTick ZeroWide544.b555 finalFixed (wideTick:ℝ) := Chain.single wideTick_valid (by decide +kernel) (by decide +kernel)
private theorem curv544 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b544 ZeroWide544.b545 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell544.state (by decide +kernel) (by decide +kernel)
private theorem curv545 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b545 ZeroWide544.b546 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell545.state (by decide +kernel) (by decide +kernel)
private theorem curv546 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b546 ZeroWide544.b547 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell546.state (by decide +kernel) (by decide +kernel)
private theorem curv547 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b547 ZeroWide544.b548 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell547.state (by decide +kernel) (by decide +kernel)
private theorem curv548 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b548 ZeroWide544.b549 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell548.state (by decide +kernel) (by decide +kernel)
private theorem curv549 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b549 ZeroWide544.b550 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell549.state (by decide +kernel) (by decide +kernel)
private theorem curv550 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b550 ZeroWide544.b551 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell550.state (by decide +kernel) (by decide +kernel)
private theorem curv551 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b551 ZeroWide544.b552 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell551.state (by decide +kernel) (by decide +kernel)
private theorem curv552 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b552 ZeroWide544.b553 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell552.state (by decide +kernel) (by decide +kernel)
private theorem curv553 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b553 ZeroWide544.b554 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell553.state (by decide +kernel) (by decide +kernel)
private theorem curv554 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b554 ZeroWide544.b555 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide544.cell554.state (by decide +kernel) (by decide +kernel)
private theorem curv555 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b555 finalFixed (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) lastFixed (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide544.b544 finalFixed (12*(wideTick:ℝ)) := by
  convert! (((((((((((curv544).join curv545).join curv546).join curv547).join curv548).join curv549).join curv550).join curv551).join curv552).join curv553).join curv554).join curv555 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature544
