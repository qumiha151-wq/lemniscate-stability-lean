import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide320
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature320
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv320 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b320 ZeroWide320.b321 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell320.state (by decide +kernel) (by decide +kernel)
private theorem curv321 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b321 ZeroWide320.b322 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell321.state (by decide +kernel) (by decide +kernel)
private theorem curv322 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b322 ZeroWide320.b323 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell322.state (by decide +kernel) (by decide +kernel)
private theorem curv323 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b323 ZeroWide320.b324 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell323.state (by decide +kernel) (by decide +kernel)
private theorem curv324 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b324 ZeroWide320.b325 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell324.state (by decide +kernel) (by decide +kernel)
private theorem curv325 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b325 ZeroWide320.b326 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell325.state (by decide +kernel) (by decide +kernel)
private theorem curv326 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b326 ZeroWide320.b327 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell326.state (by decide +kernel) (by decide +kernel)
private theorem curv327 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b327 ZeroWide320.b328 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell327.state (by decide +kernel) (by decide +kernel)
private theorem curv328 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b328 ZeroWide320.b329 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell328.state (by decide +kernel) (by decide +kernel)
private theorem curv329 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b329 ZeroWide320.b330 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell329.state (by decide +kernel) (by decide +kernel)
private theorem curv330 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b330 ZeroWide320.b331 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell330.state (by decide +kernel) (by decide +kernel)
private theorem curv331 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b331 ZeroWide320.b332 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell331.state (by decide +kernel) (by decide +kernel)
private theorem curv332 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b332 ZeroWide320.b333 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell332.state (by decide +kernel) (by decide +kernel)
private theorem curv333 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b333 ZeroWide320.b334 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell333.state (by decide +kernel) (by decide +kernel)
private theorem curv334 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b334 ZeroWide320.b335 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell334.state (by decide +kernel) (by decide +kernel)
private theorem curv335 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b335 ZeroWide320.b336 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell335.state (by decide +kernel) (by decide +kernel)
private theorem curv336 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b336 ZeroWide320.b337 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell336.state (by decide +kernel) (by decide +kernel)
private theorem curv337 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b337 ZeroWide320.b338 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell337.state (by decide +kernel) (by decide +kernel)
private theorem curv338 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b338 ZeroWide320.b339 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell338.state (by decide +kernel) (by decide +kernel)
private theorem curv339 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b339 ZeroWide320.b340 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell339.state (by decide +kernel) (by decide +kernel)
private theorem curv340 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b340 ZeroWide320.b341 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell340.state (by decide +kernel) (by decide +kernel)
private theorem curv341 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b341 ZeroWide320.b342 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell341.state (by decide +kernel) (by decide +kernel)
private theorem curv342 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b342 ZeroWide320.b343 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell342.state (by decide +kernel) (by decide +kernel)
private theorem curv343 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b343 ZeroWide320.b344 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell343.state (by decide +kernel) (by decide +kernel)
private theorem curv344 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b344 ZeroWide320.b345 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell344.state (by decide +kernel) (by decide +kernel)
private theorem curv345 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b345 ZeroWide320.b346 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell345.state (by decide +kernel) (by decide +kernel)
private theorem curv346 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b346 ZeroWide320.b347 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell346.state (by decide +kernel) (by decide +kernel)
private theorem curv347 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b347 ZeroWide320.b348 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell347.state (by decide +kernel) (by decide +kernel)
private theorem curv348 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b348 ZeroWide320.b349 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell348.state (by decide +kernel) (by decide +kernel)
private theorem curv349 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b349 ZeroWide320.b350 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell349.state (by decide +kernel) (by decide +kernel)
private theorem curv350 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b350 ZeroWide320.b351 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell350.state (by decide +kernel) (by decide +kernel)
private theorem curv351 : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b351 ZeroWide320.b352 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide320.cell351.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (-10) (-1/100) ZeroWide320.b320 ZeroWide320.b352 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv320).join curv321).join curv322).join curv323).join curv324).join curv325).join curv326).join curv327).join curv328).join curv329).join curv330).join curv331).join curv332).join curv333).join curv334).join curv335).join curv336).join curv337).join curv338).join curv339).join curv340).join curv341).join curv342).join curv343).join curv344).join curv345).join curv346).join curv347).join curv348).join curv349).join curv350).join curv351 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature320
