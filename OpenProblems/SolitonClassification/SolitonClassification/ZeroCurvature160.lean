import SolitonClassification.ZeroAngleMiddleStep
import SolitonClassification.ZeroWide160
namespace ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature160
noncomputable section
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
private theorem curv160 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b160 ZeroWide160.b161 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell160.state (by decide +kernel) (by decide +kernel)
private theorem curv161 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b161 ZeroWide160.b162 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell161.state (by decide +kernel) (by decide +kernel)
private theorem curv162 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b162 ZeroWide160.b163 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell162.state (by decide +kernel) (by decide +kernel)
private theorem curv163 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b163 ZeroWide160.b164 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell163.state (by decide +kernel) (by decide +kernel)
private theorem curv164 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b164 ZeroWide160.b165 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell164.state (by decide +kernel) (by decide +kernel)
private theorem curv165 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b165 ZeroWide160.b166 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell165.state (by decide +kernel) (by decide +kernel)
private theorem curv166 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b166 ZeroWide160.b167 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell166.state (by decide +kernel) (by decide +kernel)
private theorem curv167 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b167 ZeroWide160.b168 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell167.state (by decide +kernel) (by decide +kernel)
private theorem curv168 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b168 ZeroWide160.b169 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell168.state (by decide +kernel) (by decide +kernel)
private theorem curv169 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b169 ZeroWide160.b170 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell169.state (by decide +kernel) (by decide +kernel)
private theorem curv170 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b170 ZeroWide160.b171 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell170.state (by decide +kernel) (by decide +kernel)
private theorem curv171 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b171 ZeroWide160.b172 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell171.state (by decide +kernel) (by decide +kernel)
private theorem curv172 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b172 ZeroWide160.b173 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell172.state (by decide +kernel) (by decide +kernel)
private theorem curv173 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b173 ZeroWide160.b174 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell173.state (by decide +kernel) (by decide +kernel)
private theorem curv174 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b174 ZeroWide160.b175 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell174.state (by decide +kernel) (by decide +kernel)
private theorem curv175 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b175 ZeroWide160.b176 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell175.state (by decide +kernel) (by decide +kernel)
private theorem curv176 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b176 ZeroWide160.b177 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell176.state (by decide +kernel) (by decide +kernel)
private theorem curv177 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b177 ZeroWide160.b178 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell177.state (by decide +kernel) (by decide +kernel)
private theorem curv178 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b178 ZeroWide160.b179 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell178.state (by decide +kernel) (by decide +kernel)
private theorem curv179 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b179 ZeroWide160.b180 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell179.state (by decide +kernel) (by decide +kernel)
private theorem curv180 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b180 ZeroWide160.b181 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell180.state (by decide +kernel) (by decide +kernel)
private theorem curv181 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b181 ZeroWide160.b182 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell181.state (by decide +kernel) (by decide +kernel)
private theorem curv182 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b182 ZeroWide160.b183 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell182.state (by decide +kernel) (by decide +kernel)
private theorem curv183 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b183 ZeroWide160.b184 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell183.state (by decide +kernel) (by decide +kernel)
private theorem curv184 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b184 ZeroWide160.b185 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell184.state (by decide +kernel) (by decide +kernel)
private theorem curv185 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b185 ZeroWide160.b186 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell185.state (by decide +kernel) (by decide +kernel)
private theorem curv186 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b186 ZeroWide160.b187 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell186.state (by decide +kernel) (by decide +kernel)
private theorem curv187 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b187 ZeroWide160.b188 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell187.state (by decide +kernel) (by decide +kernel)
private theorem curv188 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b188 ZeroWide160.b189 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell188.state (by decide +kernel) (by decide +kernel)
private theorem curv189 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b189 ZeroWide160.b190 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell189.state (by decide +kernel) (by decide +kernel)
private theorem curv190 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b190 ZeroWide160.b191 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell190.state (by decide +kernel) (by decide +kernel)
private theorem curv191 : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b191 ZeroWide160.b192 (wideTick:ℝ) :=
  HalfArc.CoordinateChain.single (speed:=36) (by rfl) ZeroWide160.cell191.state (by decide +kernel) (by decide +kernel)
theorem block : HalfArc.CoordinateChain wideTick 0 (1/100) 10 ZeroWide160.b160 ZeroWide160.b192 (32*(wideTick:ℝ)) := by
  convert! (((((((((((((((((((((((((((((((curv160).join curv161).join curv162).join curv163).join curv164).join curv165).join curv166).join curv167).join curv168).join curv169).join curv170).join curv171).join curv172).join curv173).join curv174).join curv175).join curv176).join curv177).join curv178).join curv179).join curv180).join curv181).join curv182).join curv183).join curv184).join curv185).join curv186).join curv187).join curv188).join curv189).join curv190).join curv191 using 1
  ring
#print axioms block
end
end ClosedSimilarity.AxisReturn.ZeroAngle.ZeroCurvature160
