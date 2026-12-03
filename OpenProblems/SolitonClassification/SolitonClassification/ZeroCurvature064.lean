import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide064
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature064
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv64 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b64 ZeroWide064.b65 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell64.state (by decide +kernel) (by decide +kernel)
private theorem curv65 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b65 ZeroWide064.b66 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell65.state (by decide +kernel) (by decide +kernel)
private theorem curv66 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b66 ZeroWide064.b67 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell66.state (by decide +kernel) (by decide +kernel)
private theorem curv67 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b67 ZeroWide064.b68 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell67.state (by decide +kernel) (by decide +kernel)
private theorem curv68 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b68 ZeroWide064.b69 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell68.state (by decide +kernel) (by decide +kernel)
private theorem curv69 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b69 ZeroWide064.b70 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell69.state (by decide +kernel) (by decide +kernel)
private theorem curv70 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b70 ZeroWide064.b71 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell70.state (by decide +kernel) (by decide +kernel)
private theorem curv71 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b71 ZeroWide064.b72 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell71.state (by decide +kernel) (by decide +kernel)
private theorem curv72 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b72 ZeroWide064.b73 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell72.state (by decide +kernel) (by decide +kernel)
private theorem curv73 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b73 ZeroWide064.b74 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell73.state (by decide +kernel) (by decide +kernel)
private theorem curv74 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b74 ZeroWide064.b75 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell74.state (by decide +kernel) (by decide +kernel)
private theorem curv75 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b75 ZeroWide064.b76 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell75.state (by decide +kernel) (by decide +kernel)
private theorem curv76 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b76 ZeroWide064.b77 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell76.state (by decide +kernel) (by decide +kernel)
private theorem curv77 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b77 ZeroWide064.b78 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell77.state (by decide +kernel) (by decide +kernel)
private theorem curv78 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b78 ZeroWide064.b79 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell78.state (by decide +kernel) (by decide +kernel)
private theorem curv79 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b79 ZeroWide064.b80 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell79.state (by decide +kernel) (by decide +kernel)
private theorem curv80 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b80 ZeroWide064.b81 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell80.state (by decide +kernel) (by decide +kernel)
private theorem curv81 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b81 ZeroWide064.b82 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell81.state (by decide +kernel) (by decide +kernel)
private theorem curv82 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b82 ZeroWide064.b83 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell82.state (by decide +kernel) (by decide +kernel)
private theorem curv83 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b83 ZeroWide064.b84 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell83.state (by decide +kernel) (by decide +kernel)
private theorem curv84 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b84 ZeroWide064.b85 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell84.state (by decide +kernel) (by decide +kernel)
private theorem curv85 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b85 ZeroWide064.b86 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell85.state (by decide +kernel) (by decide +kernel)
private theorem curv86 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b86 ZeroWide064.b87 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell86.state (by decide +kernel) (by decide +kernel)
private theorem curv87 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b87 ZeroWide064.b88 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell87.state (by decide +kernel) (by decide +kernel)
private theorem curv88 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b88 ZeroWide064.b89 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell88.state (by decide +kernel) (by decide +kernel)
private theorem curv89 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b89 ZeroWide064.b90 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell89.state (by decide +kernel) (by decide +kernel)
private theorem curv90 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b90 ZeroWide064.b91 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell90.state (by decide +kernel) (by decide +kernel)
private theorem curv91 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b91 ZeroWide064.b92 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell91.state (by decide +kernel) (by decide +kernel)
private theorem curv92 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b92 ZeroWide064.b93 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell92.state (by decide +kernel) (by decide +kernel)
private theorem curv93 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b93 ZeroWide064.b94 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell93.state (by decide +kernel) (by decide +kernel)
private theorem curv94 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b94 ZeroWide064.b95 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell94.state (by decide +kernel) (by decide +kernel)
private theorem curv95 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b95 ZeroWide064.b96 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide064.cell95.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide064.b64 ZeroWide064.b96 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv64).join curv65).join curv66).join curv67).join curv68).join curv69).join curv70).join curv71).join curv72).join curv73).join curv74).join curv75).join curv76).join curv77).join curv78).join curv79).join curv80).join curv81).join curv82).join curv83).join curv84).join curv85).join curv86).join curv87).join curv88).join curv89).join curv90).join curv91).join curv92).join curv93).join curv94).join curv95 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature064
