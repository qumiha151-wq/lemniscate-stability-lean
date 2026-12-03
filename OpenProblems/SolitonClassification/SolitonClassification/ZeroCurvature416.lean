import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide416
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature416
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv416 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b416 ZeroWide416.b417 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell416.state (by decide +kernel) (by decide +kernel)
private theorem curv417 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b417 ZeroWide416.b418 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell417.state (by decide +kernel) (by decide +kernel)
private theorem curv418 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b418 ZeroWide416.b419 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell418.state (by decide +kernel) (by decide +kernel)
private theorem curv419 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b419 ZeroWide416.b420 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell419.state (by decide +kernel) (by decide +kernel)
private theorem curv420 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b420 ZeroWide416.b421 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell420.state (by decide +kernel) (by decide +kernel)
private theorem curv421 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b421 ZeroWide416.b422 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell421.state (by decide +kernel) (by decide +kernel)
private theorem curv422 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b422 ZeroWide416.b423 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell422.state (by decide +kernel) (by decide +kernel)
private theorem curv423 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b423 ZeroWide416.b424 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell423.state (by decide +kernel) (by decide +kernel)
private theorem curv424 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b424 ZeroWide416.b425 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell424.state (by decide +kernel) (by decide +kernel)
private theorem curv425 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b425 ZeroWide416.b426 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell425.state (by decide +kernel) (by decide +kernel)
private theorem curv426 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b426 ZeroWide416.b427 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell426.state (by decide +kernel) (by decide +kernel)
private theorem curv427 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b427 ZeroWide416.b428 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell427.state (by decide +kernel) (by decide +kernel)
private theorem curv428 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b428 ZeroWide416.b429 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell428.state (by decide +kernel) (by decide +kernel)
private theorem curv429 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b429 ZeroWide416.b430 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell429.state (by decide +kernel) (by decide +kernel)
private theorem curv430 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b430 ZeroWide416.b431 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell430.state (by decide +kernel) (by decide +kernel)
private theorem curv431 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b431 ZeroWide416.b432 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell431.state (by decide +kernel) (by decide +kernel)
private theorem curv432 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b432 ZeroWide416.b433 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell432.state (by decide +kernel) (by decide +kernel)
private theorem curv433 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b433 ZeroWide416.b434 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell433.state (by decide +kernel) (by decide +kernel)
private theorem curv434 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b434 ZeroWide416.b435 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell434.state (by decide +kernel) (by decide +kernel)
private theorem curv435 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b435 ZeroWide416.b436 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell435.state (by decide +kernel) (by decide +kernel)
private theorem curv436 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b436 ZeroWide416.b437 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell436.state (by decide +kernel) (by decide +kernel)
private theorem curv437 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b437 ZeroWide416.b438 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell437.state (by decide +kernel) (by decide +kernel)
private theorem curv438 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b438 ZeroWide416.b439 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell438.state (by decide +kernel) (by decide +kernel)
private theorem curv439 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b439 ZeroWide416.b440 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell439.state (by decide +kernel) (by decide +kernel)
private theorem curv440 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b440 ZeroWide416.b441 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell440.state (by decide +kernel) (by decide +kernel)
private theorem curv441 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b441 ZeroWide416.b442 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell441.state (by decide +kernel) (by decide +kernel)
private theorem curv442 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b442 ZeroWide416.b443 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell442.state (by decide +kernel) (by decide +kernel)
private theorem curv443 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b443 ZeroWide416.b444 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell443.state (by decide +kernel) (by decide +kernel)
private theorem curv444 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b444 ZeroWide416.b445 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell444.state (by decide +kernel) (by decide +kernel)
private theorem curv445 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b445 ZeroWide416.b446 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell445.state (by decide +kernel) (by decide +kernel)
private theorem curv446 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b446 ZeroWide416.b447 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell446.state (by decide +kernel) (by decide +kernel)
private theorem curv447 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b447 ZeroWide416.b448 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide416.cell447.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide416.b416 ZeroWide416.b448 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv416).join curv417).join curv418).join curv419).join curv420).join curv421).join curv422).join curv423).join curv424).join curv425).join curv426).join curv427).join curv428).join curv429).join curv430).join curv431).join curv432).join curv433).join curv434).join curv435).join curv436).join curv437).join curv438).join curv439).join curv440).join curv441).join curv442).join curv443).join curv444).join curv445).join curv446).join curv447 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature416
