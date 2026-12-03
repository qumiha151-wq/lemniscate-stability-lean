import SolitonClassification.AxisJointSteps
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh3Center0000
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def tick : ℚ := (9012006798306977/1208000000000000000:ℚ)
theorem tick_ok : tick∈Icc 0 universalStepCap := by norm_num [tick,universalStepCap]
def b0 : Box := ⟨#[⟨20225831990076477000000000000,1⟩,⟨0,0⟩,⟨-16997539265711240000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def b1 : Box := ⟨#[⟨20225153760881649207760540772,1003⟩,⟨-22727602644145158401824030,1002⟩,⟨-16996167179565004012043530899,1003⟩,⟨-181863699838552391558765171,1004⟩,⟨0,1002⟩,⟨150888491703972794217552397,1004⟩],rfl⟩
def b2 : Box := ⟨#[⟨20223119228543484556246347722,2065⟩,⟨-45450003149008791311992191,2011⟩,⟨-16992051639264681349815782110,2020⟩,⟨-363668800506762047451198844,2036⟩,⟨0,2004⟩,⟨301766864247466892187078321,2015⟩],rfl⟩
def b3 : Box := ⟨#[⟨20219728858694713521437986893,3187⟩,⟨-68162002934648419364611182,3027⟩,⟨-16985194798504885858211369026,3054⟩,⟨-545356745091927758999437417,3098⟩,⟨0,3006⟩,⟨452625000786098501519380139,3034⟩],rfl⟩
def b4 : Box := ⟨#[⟨20214983427035935254656788861,4370⟩,⟨-90858410535309174316164617,4051⟩,⟨-16975600244376041384198375120,4105⟩,⟨-726869061140889232312817505,4190⟩,⟨0,4008⟩,⟨603452789106089025936554238,4062⟩],rfl⟩
theorem cell0 : Chain tick b0 b1 (tick:ℝ) :=
  Chain.precise_center tick_ok (by decide +kernel) (by decide +kernel)
theorem cell1 : Chain tick b1 b2 (tick:ℝ) :=
  Chain.precise_center tick_ok (by decide +kernel) (by decide +kernel)
theorem cell2 : Chain tick b2 b3 (tick:ℝ) :=
  Chain.precise_center tick_ok (by decide +kernel) (by decide +kernel)
theorem cell3 : Chain tick b3 b4 (tick:ℝ) :=
  Chain.precise_center tick_ok (by decide +kernel) (by decide +kernel)
theorem block : Chain tick b0 b4 (4*(tick:ℝ)) := by
  convert! (((cell0).join cell1).join cell2).join cell3 using 1
  ring
end ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh3Center0000
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh3Center0000.block
