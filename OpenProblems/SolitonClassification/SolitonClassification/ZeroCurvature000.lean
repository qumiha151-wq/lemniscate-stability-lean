import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide000
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature000
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv0 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b0 ZeroWide000.b1 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell0.state (by decide +kernel) (by decide +kernel)
private theorem curv1 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b1 ZeroWide000.b2 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell1.state (by decide +kernel) (by decide +kernel)
private theorem curv2 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b2 ZeroWide000.b3 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell2.state (by decide +kernel) (by decide +kernel)
private theorem curv3 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b3 ZeroWide000.b4 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell3.state (by decide +kernel) (by decide +kernel)
private theorem curv4 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b4 ZeroWide000.b5 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell4.state (by decide +kernel) (by decide +kernel)
private theorem curv5 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b5 ZeroWide000.b6 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell5.state (by decide +kernel) (by decide +kernel)
private theorem curv6 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b6 ZeroWide000.b7 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell6.state (by decide +kernel) (by decide +kernel)
private theorem curv7 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b7 ZeroWide000.b8 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell7.state (by decide +kernel) (by decide +kernel)
private theorem curv8 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b8 ZeroWide000.b9 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell8.state (by decide +kernel) (by decide +kernel)
private theorem curv9 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b9 ZeroWide000.b10 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell9.state (by decide +kernel) (by decide +kernel)
private theorem curv10 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b10 ZeroWide000.b11 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell10.state (by decide +kernel) (by decide +kernel)
private theorem curv11 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b11 ZeroWide000.b12 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell11.state (by decide +kernel) (by decide +kernel)
private theorem curv12 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b12 ZeroWide000.b13 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell12.state (by decide +kernel) (by decide +kernel)
private theorem curv13 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b13 ZeroWide000.b14 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell13.state (by decide +kernel) (by decide +kernel)
private theorem curv14 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b14 ZeroWide000.b15 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell14.state (by decide +kernel) (by decide +kernel)
private theorem curv15 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b15 ZeroWide000.b16 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell15.state (by decide +kernel) (by decide +kernel)
private theorem curv16 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b16 ZeroWide000.b17 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell16.state (by decide +kernel) (by decide +kernel)
private theorem curv17 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b17 ZeroWide000.b18 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell17.state (by decide +kernel) (by decide +kernel)
private theorem curv18 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b18 ZeroWide000.b19 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell18.state (by decide +kernel) (by decide +kernel)
private theorem curv19 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b19 ZeroWide000.b20 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell19.state (by decide +kernel) (by decide +kernel)
private theorem curv20 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b20 ZeroWide000.b21 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell20.state (by decide +kernel) (by decide +kernel)
private theorem curv21 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b21 ZeroWide000.b22 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell21.state (by decide +kernel) (by decide +kernel)
private theorem curv22 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b22 ZeroWide000.b23 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell22.state (by decide +kernel) (by decide +kernel)
private theorem curv23 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b23 ZeroWide000.b24 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell23.state (by decide +kernel) (by decide +kernel)
private theorem curv24 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b24 ZeroWide000.b25 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell24.state (by decide +kernel) (by decide +kernel)
private theorem curv25 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b25 ZeroWide000.b26 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell25.state (by decide +kernel) (by decide +kernel)
private theorem curv26 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b26 ZeroWide000.b27 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell26.state (by decide +kernel) (by decide +kernel)
private theorem curv27 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b27 ZeroWide000.b28 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell27.state (by decide +kernel) (by decide +kernel)
private theorem curv28 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b28 ZeroWide000.b29 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell28.state (by decide +kernel) (by decide +kernel)
private theorem curv29 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b29 ZeroWide000.b30 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell29.state (by decide +kernel) (by decide +kernel)
private theorem curv30 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b30 ZeroWide000.b31 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell30.state (by decide +kernel) (by decide +kernel)
private theorem curv31 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b31 ZeroWide000.b32 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide000.cell31.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide000.b0 ZeroWide000.b32 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv0).join curv1).join curv2).join curv3).join curv4).join curv5).join curv6).join curv7).join curv8).join curv9).join curv10).join curv11).join curv12).join curv13).join curv14).join curv15).join curv16).join curv17).join curv18).join curv19).join curv20).join curv21).join curv22).join curv23).join curv24).join curv25).join curv26).join curv27).join curv28).join curv29).join curv30).join curv31 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature000
