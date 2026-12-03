import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide256
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature256
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv256 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b256 ZeroWide256.b257 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell256.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv257 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b257 ZeroWide256.b258 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell257.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv258 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b258 ZeroWide256.b259 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell258.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv259 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b259 ZeroWide256.b260 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell259.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv260 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b260 ZeroWide256.b261 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell260.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv261 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b261 ZeroWide256.b262 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell261.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv262 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b262 ZeroWide256.b263 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell262.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv263 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b263 ZeroWide256.b264 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell263.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv264 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b264 ZeroWide256.b265 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell264.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv265 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b265 ZeroWide256.b266 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell265.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv266 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b266 ZeroWide256.b267 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell266.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv267 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b267 ZeroWide256.b268 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell267.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv268 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b268 ZeroWide256.b269 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell268.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv269 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b269 ZeroWide256.b270 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell269.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv270 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b270 ZeroWide256.b271 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell270.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv271 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b271 ZeroWide256.b272 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell271.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv272 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b272 ZeroWide256.b273 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell272.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv273 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b273 ZeroWide256.b274 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell273.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv274 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b274 ZeroWide256.b275 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell274.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv275 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b275 ZeroWide256.b276 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell275.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv276 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b276 ZeroWide256.b277 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell276.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv277 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b277 ZeroWide256.b278 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell277.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv278 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b278 ZeroWide256.b279 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell278.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv279 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b279 ZeroWide256.b280 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell279.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv280 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b280 ZeroWide256.b281 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell280.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv281 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b281 ZeroWide256.b282 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell281.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv282 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b282 ZeroWide256.b283 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell282.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv283 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b283 ZeroWide256.b284 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell283.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv284 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b284 ZeroWide256.b285 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell284.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv285 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b285 ZeroWide256.b286 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell285.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv286 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b286 ZeroWide256.b287 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell286.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
private theorem curv287 : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b287 ZeroWide256.b288 (wideTick:ℝ) :=
  middle_cell (HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide256.cell287.state (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) ZeroWide256.b256 ZeroWide256.b288 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv256).join curv257).join curv258).join curv259).join curv260).join curv261).join curv262).join curv263).join curv264).join curv265).join curv266).join curv267).join curv268).join curv269).join curv270).join curv271).join curv272).join curv273).join curv274).join curv275).join curv276).join curv277).join curv278).join curv279).join curv280).join curv281).join curv282).join curv283).join curv284).join curv285).join curv286).join curv287 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature256
