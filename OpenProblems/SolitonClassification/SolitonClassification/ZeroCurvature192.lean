import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide192
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature192
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv192 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b192 ZeroWide192.b193 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell192.state (by decide +kernel) (by decide +kernel)
private theorem curv193 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b193 ZeroWide192.b194 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell193.state (by decide +kernel) (by decide +kernel)
private theorem curv194 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b194 ZeroWide192.b195 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell194.state (by decide +kernel) (by decide +kernel)
private theorem curv195 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b195 ZeroWide192.b196 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell195.state (by decide +kernel) (by decide +kernel)
private theorem curv196 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b196 ZeroWide192.b197 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell196.state (by decide +kernel) (by decide +kernel)
private theorem curv197 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b197 ZeroWide192.b198 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell197.state (by decide +kernel) (by decide +kernel)
private theorem curv198 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b198 ZeroWide192.b199 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell198.state (by decide +kernel) (by decide +kernel)
private theorem curv199 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b199 ZeroWide192.b200 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell199.state (by decide +kernel) (by decide +kernel)
private theorem curv200 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b200 ZeroWide192.b201 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell200.state (by decide +kernel) (by decide +kernel)
private theorem curv201 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b201 ZeroWide192.b202 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell201.state (by decide +kernel) (by decide +kernel)
private theorem curv202 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b202 ZeroWide192.b203 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell202.state (by decide +kernel) (by decide +kernel)
private theorem curv203 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b203 ZeroWide192.b204 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell203.state (by decide +kernel) (by decide +kernel)
private theorem curv204 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b204 ZeroWide192.b205 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell204.state (by decide +kernel) (by decide +kernel)
private theorem curv205 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b205 ZeroWide192.b206 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell205.state (by decide +kernel) (by decide +kernel)
private theorem curv206 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b206 ZeroWide192.b207 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell206.state (by decide +kernel) (by decide +kernel)
private theorem curv207 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b207 ZeroWide192.b208 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell207.state (by decide +kernel) (by decide +kernel)
private theorem curv208 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b208 ZeroWide192.b209 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell208.state (by decide +kernel) (by decide +kernel)
private theorem curv209 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b209 ZeroWide192.b210 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell209.state (by decide +kernel) (by decide +kernel)
private theorem curv210 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b210 ZeroWide192.b211 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell210.state (by decide +kernel) (by decide +kernel)
private theorem curv211 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b211 ZeroWide192.b212 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell211.state (by decide +kernel) (by decide +kernel)
private theorem curv212 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b212 ZeroWide192.b213 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell212.state (by decide +kernel) (by decide +kernel)
private theorem curv213 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b213 ZeroWide192.b214 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell213.state (by decide +kernel) (by decide +kernel)
private theorem curv214 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b214 ZeroWide192.b215 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell214.state (by decide +kernel) (by decide +kernel)
private theorem curv215 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b215 ZeroWide192.b216 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell215.state (by decide +kernel) (by decide +kernel)
private theorem curv216 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b216 ZeroWide192.b217 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell216.state (by decide +kernel) (by decide +kernel)
private theorem curv217 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b217 ZeroWide192.b218 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell217.state (by decide +kernel) (by decide +kernel)
private theorem curv218 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b218 ZeroWide192.b219 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell218.state (by decide +kernel) (by decide +kernel)
private theorem curv219 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b219 ZeroWide192.b220 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell219.state (by decide +kernel) (by decide +kernel)
private theorem curv220 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b220 ZeroWide192.b221 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell220.state (by decide +kernel) (by decide +kernel)
private theorem curv221 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b221 ZeroWide192.b222 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell221.state (by decide +kernel) (by decide +kernel)
private theorem curv222 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b222 ZeroWide192.b223 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell222.state (by decide +kernel) (by decide +kernel)
private theorem curv223 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b223 ZeroWide192.b224 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide192.cell223.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide192.b192 ZeroWide192.b224 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv192).join curv193).join curv194).join curv195).join curv196).join curv197).join curv198).join curv199).join curv200).join curv201).join curv202).join curv203).join curv204).join curv205).join curv206).join curv207).join curv208).join curv209).join curv210).join curv211).join curv212).join curv213).join curv214).join curv215).join curv216).join curv217).join curv218).join curv219).join curv220).join curv221).join curv222).join curv223 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature192
