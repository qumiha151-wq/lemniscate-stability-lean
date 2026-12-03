import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide032
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature032
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv32 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b32 ZeroWide032.b33 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell32.state (by decide +kernel) (by decide +kernel)
private theorem curv33 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b33 ZeroWide032.b34 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell33.state (by decide +kernel) (by decide +kernel)
private theorem curv34 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b34 ZeroWide032.b35 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell34.state (by decide +kernel) (by decide +kernel)
private theorem curv35 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b35 ZeroWide032.b36 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell35.state (by decide +kernel) (by decide +kernel)
private theorem curv36 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b36 ZeroWide032.b37 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell36.state (by decide +kernel) (by decide +kernel)
private theorem curv37 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b37 ZeroWide032.b38 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell37.state (by decide +kernel) (by decide +kernel)
private theorem curv38 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b38 ZeroWide032.b39 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell38.state (by decide +kernel) (by decide +kernel)
private theorem curv39 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b39 ZeroWide032.b40 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell39.state (by decide +kernel) (by decide +kernel)
private theorem curv40 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b40 ZeroWide032.b41 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell40.state (by decide +kernel) (by decide +kernel)
private theorem curv41 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b41 ZeroWide032.b42 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell41.state (by decide +kernel) (by decide +kernel)
private theorem curv42 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b42 ZeroWide032.b43 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell42.state (by decide +kernel) (by decide +kernel)
private theorem curv43 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b43 ZeroWide032.b44 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell43.state (by decide +kernel) (by decide +kernel)
private theorem curv44 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b44 ZeroWide032.b45 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell44.state (by decide +kernel) (by decide +kernel)
private theorem curv45 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b45 ZeroWide032.b46 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell45.state (by decide +kernel) (by decide +kernel)
private theorem curv46 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b46 ZeroWide032.b47 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell46.state (by decide +kernel) (by decide +kernel)
private theorem curv47 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b47 ZeroWide032.b48 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell47.state (by decide +kernel) (by decide +kernel)
private theorem curv48 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b48 ZeroWide032.b49 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell48.state (by decide +kernel) (by decide +kernel)
private theorem curv49 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b49 ZeroWide032.b50 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell49.state (by decide +kernel) (by decide +kernel)
private theorem curv50 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b50 ZeroWide032.b51 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell50.state (by decide +kernel) (by decide +kernel)
private theorem curv51 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b51 ZeroWide032.b52 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell51.state (by decide +kernel) (by decide +kernel)
private theorem curv52 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b52 ZeroWide032.b53 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell52.state (by decide +kernel) (by decide +kernel)
private theorem curv53 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b53 ZeroWide032.b54 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell53.state (by decide +kernel) (by decide +kernel)
private theorem curv54 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b54 ZeroWide032.b55 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell54.state (by decide +kernel) (by decide +kernel)
private theorem curv55 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b55 ZeroWide032.b56 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell55.state (by decide +kernel) (by decide +kernel)
private theorem curv56 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b56 ZeroWide032.b57 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell56.state (by decide +kernel) (by decide +kernel)
private theorem curv57 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b57 ZeroWide032.b58 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell57.state (by decide +kernel) (by decide +kernel)
private theorem curv58 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b58 ZeroWide032.b59 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell58.state (by decide +kernel) (by decide +kernel)
private theorem curv59 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b59 ZeroWide032.b60 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell59.state (by decide +kernel) (by decide +kernel)
private theorem curv60 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b60 ZeroWide032.b61 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell60.state (by decide +kernel) (by decide +kernel)
private theorem curv61 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b61 ZeroWide032.b62 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell61.state (by decide +kernel) (by decide +kernel)
private theorem curv62 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b62 ZeroWide032.b63 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell62.state (by decide +kernel) (by decide +kernel)
private theorem curv63 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b63 ZeroWide032.b64 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide032.cell63.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide032.b32 ZeroWide032.b64 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv32).join curv33).join curv34).join curv35).join curv36).join curv37).join curv38).join curv39).join curv40).join curv41).join curv42).join curv43).join curv44).join curv45).join curv46).join curv47).join curv48).join curv49).join curv50).join curv51).join curv52).join curv53).join curv54).join curv55).join curv56).join curv57).join curv58).join curv59).join curv60).join curv61).join curv62).join curv63 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature032
