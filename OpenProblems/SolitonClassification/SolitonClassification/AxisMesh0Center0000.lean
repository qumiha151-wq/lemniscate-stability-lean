import SolitonClassification.AxisJointSteps
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh0Center0000
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def tick : ℚ := (1135762385235897/152200000000000000:ℚ)
theorem tick_ok : tick∈Icc 0 universalStepCap := by norm_num [tick,universalStepCap]
def b0 : Box := ⟨#[⟨4758951071838589000000000000,1⟩,⟨0,0⟩,⟨-3811513445299267700000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def b1 : Box := ⟨#[⟨4759042191651936602561284916,1003⟩,⟨3052683052129612702889023,1002⟩,⟨-3811621914982282651789679146,1003⟩,⟨61087081502195821718064500,1002⟩,⟨0,1002⟩,⟨35512957406942854898778354,1002⟩],rfl⟩
def b2 : Box := ⟨#[⟨4759315555408449672940047476,2064⟩,⟨6105510713710129641610848,2005⟩,⟨-3811947334204020686438958466,2008⟩,⟨122172874195009515550306636,2011⟩,⟨0,2004⟩,⟨71027274751778352676130023,2012⟩],rfl⟩
def b3 : Box := ⟨#[⟨4759771176057627723560422839,3185⟩,⟨9158627597164336322722489,3009⟩,⟨-3812489733482182525965556306,3017⟩,⟨183256088995221130611730133,3027⟩,⟨0,3006⟩,⟨106544312036820967452856661,3030⟩],rfl⟩
def b4 : Box := ⟨#[⟨4760409075182265497157522845,4366⟩,⟨12212178320852333574970083,4015⟩,⟨-3813249163678339372550771490,4030⟩,⟨244335436271874788221222105,4049⟩,⟨0,4008⟩,⟨142065429393230159531206575,4056⟩],rfl⟩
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
end ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh0Center0000
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh0Center0000.block
