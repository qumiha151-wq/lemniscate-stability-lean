import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide128
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature128
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv128 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b128 ZeroWide128.b129 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell128.state (by decide +kernel) (by decide +kernel)
private theorem curv129 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b129 ZeroWide128.b130 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell129.state (by decide +kernel) (by decide +kernel)
private theorem curv130 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b130 ZeroWide128.b131 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell130.state (by decide +kernel) (by decide +kernel)
private theorem curv131 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b131 ZeroWide128.b132 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell131.state (by decide +kernel) (by decide +kernel)
private theorem curv132 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b132 ZeroWide128.b133 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell132.state (by decide +kernel) (by decide +kernel)
private theorem curv133 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b133 ZeroWide128.b134 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell133.state (by decide +kernel) (by decide +kernel)
private theorem curv134 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b134 ZeroWide128.b135 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell134.state (by decide +kernel) (by decide +kernel)
private theorem curv135 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b135 ZeroWide128.b136 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell135.state (by decide +kernel) (by decide +kernel)
private theorem curv136 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b136 ZeroWide128.b137 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell136.state (by decide +kernel) (by decide +kernel)
private theorem curv137 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b137 ZeroWide128.b138 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell137.state (by decide +kernel) (by decide +kernel)
private theorem curv138 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b138 ZeroWide128.b139 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell138.state (by decide +kernel) (by decide +kernel)
private theorem curv139 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b139 ZeroWide128.b140 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell139.state (by decide +kernel) (by decide +kernel)
private theorem curv140 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b140 ZeroWide128.b141 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell140.state (by decide +kernel) (by decide +kernel)
private theorem curv141 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b141 ZeroWide128.b142 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell141.state (by decide +kernel) (by decide +kernel)
private theorem curv142 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b142 ZeroWide128.b143 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell142.state (by decide +kernel) (by decide +kernel)
private theorem curv143 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b143 ZeroWide128.b144 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell143.state (by decide +kernel) (by decide +kernel)
private theorem curv144 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b144 ZeroWide128.b145 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell144.state (by decide +kernel) (by decide +kernel)
private theorem curv145 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b145 ZeroWide128.b146 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell145.state (by decide +kernel) (by decide +kernel)
private theorem curv146 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b146 ZeroWide128.b147 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell146.state (by decide +kernel) (by decide +kernel)
private theorem curv147 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b147 ZeroWide128.b148 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell147.state (by decide +kernel) (by decide +kernel)
private theorem curv148 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b148 ZeroWide128.b149 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell148.state (by decide +kernel) (by decide +kernel)
private theorem curv149 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b149 ZeroWide128.b150 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell149.state (by decide +kernel) (by decide +kernel)
private theorem curv150 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b150 ZeroWide128.b151 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell150.state (by decide +kernel) (by decide +kernel)
private theorem curv151 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b151 ZeroWide128.b152 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell151.state (by decide +kernel) (by decide +kernel)
private theorem curv152 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b152 ZeroWide128.b153 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell152.state (by decide +kernel) (by decide +kernel)
private theorem curv153 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b153 ZeroWide128.b154 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell153.state (by decide +kernel) (by decide +kernel)
private theorem curv154 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b154 ZeroWide128.b155 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell154.state (by decide +kernel) (by decide +kernel)
private theorem curv155 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b155 ZeroWide128.b156 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell155.state (by decide +kernel) (by decide +kernel)
private theorem curv156 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b156 ZeroWide128.b157 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell156.state (by decide +kernel) (by decide +kernel)
private theorem curv157 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b157 ZeroWide128.b158 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell157.state (by decide +kernel) (by decide +kernel)
private theorem curv158 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b158 ZeroWide128.b159 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell158.state (by decide +kernel) (by decide +kernel)
private theorem curv159 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b159 ZeroWide128.b160 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide128.cell159.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide128.b128 ZeroWide128.b160 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv128).join curv129).join curv130).join curv131).join curv132).join curv133).join curv134).join curv135).join curv136).join curv137).join curv138).join curv139).join curv140).join curv141).join curv142).join curv143).join curv144).join curv145).join curv146).join curv147).join curv148).join curv149).join curv150).join curv151).join curv152).join curv153).join curv154).join curv155).join curv156).join curv157).join curv158).join curv159 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature128
