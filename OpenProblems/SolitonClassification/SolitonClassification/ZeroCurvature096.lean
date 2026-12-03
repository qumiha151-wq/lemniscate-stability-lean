import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide096
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature096
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv96 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b96 ZeroWide096.b97 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell96.state (by decide +kernel) (by decide +kernel)
private theorem curv97 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b97 ZeroWide096.b98 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell97.state (by decide +kernel) (by decide +kernel)
private theorem curv98 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b98 ZeroWide096.b99 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell98.state (by decide +kernel) (by decide +kernel)
private theorem curv99 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b99 ZeroWide096.b100 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell99.state (by decide +kernel) (by decide +kernel)
private theorem curv100 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b100 ZeroWide096.b101 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell100.state (by decide +kernel) (by decide +kernel)
private theorem curv101 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b101 ZeroWide096.b102 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell101.state (by decide +kernel) (by decide +kernel)
private theorem curv102 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b102 ZeroWide096.b103 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell102.state (by decide +kernel) (by decide +kernel)
private theorem curv103 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b103 ZeroWide096.b104 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell103.state (by decide +kernel) (by decide +kernel)
private theorem curv104 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b104 ZeroWide096.b105 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell104.state (by decide +kernel) (by decide +kernel)
private theorem curv105 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b105 ZeroWide096.b106 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell105.state (by decide +kernel) (by decide +kernel)
private theorem curv106 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b106 ZeroWide096.b107 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell106.state (by decide +kernel) (by decide +kernel)
private theorem curv107 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b107 ZeroWide096.b108 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell107.state (by decide +kernel) (by decide +kernel)
private theorem curv108 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b108 ZeroWide096.b109 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell108.state (by decide +kernel) (by decide +kernel)
private theorem curv109 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b109 ZeroWide096.b110 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell109.state (by decide +kernel) (by decide +kernel)
private theorem curv110 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b110 ZeroWide096.b111 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell110.state (by decide +kernel) (by decide +kernel)
private theorem curv111 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b111 ZeroWide096.b112 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell111.state (by decide +kernel) (by decide +kernel)
private theorem curv112 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b112 ZeroWide096.b113 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell112.state (by decide +kernel) (by decide +kernel)
private theorem curv113 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b113 ZeroWide096.b114 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell113.state (by decide +kernel) (by decide +kernel)
private theorem curv114 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b114 ZeroWide096.b115 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell114.state (by decide +kernel) (by decide +kernel)
private theorem curv115 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b115 ZeroWide096.b116 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell115.state (by decide +kernel) (by decide +kernel)
private theorem curv116 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b116 ZeroWide096.b117 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell116.state (by decide +kernel) (by decide +kernel)
private theorem curv117 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b117 ZeroWide096.b118 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell117.state (by decide +kernel) (by decide +kernel)
private theorem curv118 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b118 ZeroWide096.b119 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell118.state (by decide +kernel) (by decide +kernel)
private theorem curv119 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b119 ZeroWide096.b120 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell119.state (by decide +kernel) (by decide +kernel)
private theorem curv120 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b120 ZeroWide096.b121 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell120.state (by decide +kernel) (by decide +kernel)
private theorem curv121 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b121 ZeroWide096.b122 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell121.state (by decide +kernel) (by decide +kernel)
private theorem curv122 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b122 ZeroWide096.b123 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell122.state (by decide +kernel) (by decide +kernel)
private theorem curv123 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b123 ZeroWide096.b124 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell123.state (by decide +kernel) (by decide +kernel)
private theorem curv124 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b124 ZeroWide096.b125 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell124.state (by decide +kernel) (by decide +kernel)
private theorem curv125 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b125 ZeroWide096.b126 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell125.state (by decide +kernel) (by decide +kernel)
private theorem curv126 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b126 ZeroWide096.b127 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell126.state (by decide +kernel) (by decide +kernel)
private theorem curv127 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b127 ZeroWide096.b128 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide096.cell127.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide096.b96 ZeroWide096.b128 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv96).join curv97).join curv98).join curv99).join curv100).join curv101).join curv102).join curv103).join curv104).join curv105).join curv106).join curv107).join curv108).join curv109).join curv110).join curv111).join curv112).join curv113).join curv114).join curv115).join curv116).join curv117).join curv118).join curv119).join curv120).join curv121).join curv122).join curv123).join curv124).join curv125).join curv126).join curv127 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature096
