import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide224
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature224
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv224 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b224 ZeroWide224.b225 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell224.state (by decide +kernel) (by decide +kernel)
private theorem curv225 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b225 ZeroWide224.b226 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell225.state (by decide +kernel) (by decide +kernel)
private theorem curv226 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b226 ZeroWide224.b227 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell226.state (by decide +kernel) (by decide +kernel)
private theorem curv227 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b227 ZeroWide224.b228 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell227.state (by decide +kernel) (by decide +kernel)
private theorem curv228 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b228 ZeroWide224.b229 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell228.state (by decide +kernel) (by decide +kernel)
private theorem curv229 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b229 ZeroWide224.b230 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell229.state (by decide +kernel) (by decide +kernel)
private theorem curv230 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b230 ZeroWide224.b231 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell230.state (by decide +kernel) (by decide +kernel)
private theorem curv231 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b231 ZeroWide224.b232 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell231.state (by decide +kernel) (by decide +kernel)
private theorem curv232 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b232 ZeroWide224.b233 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell232.state (by decide +kernel) (by decide +kernel)
private theorem curv233 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b233 ZeroWide224.b234 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell233.state (by decide +kernel) (by decide +kernel)
private theorem curv234 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b234 ZeroWide224.b235 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell234.state (by decide +kernel) (by decide +kernel)
private theorem curv235 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b235 ZeroWide224.b236 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell235.state (by decide +kernel) (by decide +kernel)
private theorem curv236 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b236 ZeroWide224.b237 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell236.state (by decide +kernel) (by decide +kernel)
private theorem curv237 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b237 ZeroWide224.b238 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell237.state (by decide +kernel) (by decide +kernel)
private theorem curv238 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b238 ZeroWide224.b239 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell238.state (by decide +kernel) (by decide +kernel)
private theorem curv239 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b239 ZeroWide224.b240 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell239.state (by decide +kernel) (by decide +kernel)
private theorem curv240 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b240 ZeroWide224.b241 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell240.state (by decide +kernel) (by decide +kernel)
private theorem curv241 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b241 ZeroWide224.b242 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell241.state (by decide +kernel) (by decide +kernel)
private theorem curv242 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b242 ZeroWide224.b243 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell242.state (by decide +kernel) (by decide +kernel)
private theorem curv243 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b243 ZeroWide224.b244 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell243.state (by decide +kernel) (by decide +kernel)
private theorem curv244 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b244 ZeroWide224.b245 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell244.state (by decide +kernel) (by decide +kernel)
private theorem curv245 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b245 ZeroWide224.b246 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell245.state (by decide +kernel) (by decide +kernel)
private theorem curv246 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b246 ZeroWide224.b247 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell246.state (by decide +kernel) (by decide +kernel)
private theorem curv247 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b247 ZeroWide224.b248 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell247.state (by decide +kernel) (by decide +kernel)
private theorem curv248 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b248 ZeroWide224.b249 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell248.state (by decide +kernel) (by decide +kernel)
private theorem curv249 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b249 ZeroWide224.b250 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell249.state (by decide +kernel) (by decide +kernel)
private theorem curv250 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b250 ZeroWide224.b251 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell250.state (by decide +kernel) (by decide +kernel)
private theorem curv251 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b251 ZeroWide224.b252 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell251.state (by decide +kernel) (by decide +kernel)
private theorem curv252 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b252 ZeroWide224.b253 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell252.state (by decide +kernel) (by decide +kernel)
private theorem curv253 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b253 ZeroWide224.b254 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell253.state (by decide +kernel) (by decide +kernel)
private theorem curv254 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b254 ZeroWide224.b255 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell254.state (by decide +kernel) (by decide +kernel)
private theorem curv255 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b255 ZeroWide224.b256 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide224.cell255.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide224.b224 ZeroWide224.b256 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv224).join curv225).join curv226).join curv227).join curv228).join curv229).join curv230).join curv231).join curv232).join curv233).join curv234).join curv235).join curv236).join curv237).join curv238).join curv239).join curv240).join curv241).join curv242).join curv243).join curv244).join curv245).join curv246).join curv247).join curv248).join curv249).join curv250).join curv251).join curv252).join curv253).join curv254).join curv255 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature224
