import SolitonClassification.AxisJointSteps
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh1Center0000
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def tick : ℚ := (6498190601749599/871000000000000000:ℚ)
theorem tick_ok : tick∈Icc 0 universalStepCap := by norm_num [tick,universalStepCap]
def b0 : Box := ⟨#[⟨19938037859302670000000000000,1⟩,⟨0,0⟩,⟨-16742848235233003000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def b1 : Box := ⟨#[⟨19937400930894991248597566967,1003⟩,⟨-21342654252320561247965293,1002⟩,⟨-16741550866098081491408509016,1003⟩,⟨-174434537515553148557380883,1004⟩,⟨0,1002⟩,⟨148748324451437054217913487,1004⟩],rfl⟩
def b2 : Box := ⟨#[⟨19935490284840456621734399143,2065⟩,⟨-42680645315262096507964828,2011⟩,⟨-16737659412695386394568395937,2020⟩,⟨-348814573863147276152223631,2036⟩,⟨0,2004⟩,⟨297487145501116177904886120,2015⟩],rfl⟩
def b3 : Box := ⟨#[⟨19932306338553771436739876040,3187⟩,⟨-64009313041772341102145748,3027⟩,⟨-16731175836401133108916676385,3053⟩,⟨-523085645592455925499195888,3097⟩,⟨0,3006⟩,⟨446206961823617228291183773,3034⟩],rfl⟩
def b4 : Box := ⟨#[⟨19927849787423555434780984709,4370⟩,⟨-85324003365786287519314325,4050⟩,⟨-16722103404076716084017373610,4103⟩,⟨-697193364640705388108002569,4188⟩,⟨0,4008⟩,⟨594898276244841070146973898,4062⟩],rfl⟩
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
end ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh1Center0000
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh1Center0000.block
