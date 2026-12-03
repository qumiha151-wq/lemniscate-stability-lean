import SolitonClassification.AxisJointSteps
open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh2Center0000
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
def tick : ℚ := (822362224888693/110200000000000000:ℚ)
theorem tick_ok : tick∈Icc 0 universalStepCap := by norm_num [tick,universalStepCap]
def b0 : Box := ⟨#[⟨13504867971136052000000000000,1⟩,⟨0,0⟩,⟨-11202356876920174000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def b1 : Box := ⟨#[⟨13504836984868665044018498119,1003⟩,⟨-1038089371052754476108109,1002⟩,⟨-11202164026496793188308067142,1003⟩,⟨-38271459434489353216136441,1002⟩,⟨0,1002⟩,⟨100779353699164188587027755,1003⟩],rfl⟩
def b2 : Box := ⟨#[⟨13504744020047860313930604078,2064⟩,⟨-2076380366948365949693106,2007⟩,⟨-11201585500078659406542104279,2015⟩,⟨-76538513819149953028191223,2023⟩,⟨0,2004⟩,⟨201558244916282700026336957,2014⟩],rfl⟩
def b3 : Box := ⟨#[⟨13504589058619877068341105241,3186⟩,⟨-3115074539805787680738779,3016⟩,⟨-11200621372219082979563676462,3037⟩,⟨-114796758611465663721846899,3063⟩,⟨0,3006⟩,⟨302336211079487573727478011,3033⟩],rfl⟩
def b4 : Box := ⟨#[⟨13504372070502349616518176093,4368⟩,⟨-4154373296316439722679486,4029⟩,⟨-11199271767164528123593594387,4070⟩,⟨-153041790283544608711255774,4123⟩,⟨0,4008⟩,⟨403112789437298680363449435,4060⟩],rfl⟩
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
end ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh2Center0000
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.AxisMesh2Center0000.block
