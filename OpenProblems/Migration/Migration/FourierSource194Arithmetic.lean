import Migration.FourierPackedCounts
import Migration.FourierSource194Angle
import Migration.FourierSource194WitnessC
import Migration.FourierSource194WitnessB
import Migration.FourierSource194WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source194

def vSpec : Spec := ⟨1,41130,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart000 : packedCounts vSpec angleWidths anglePart000=(15672761483406,10298861675887564068749312) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart001 : packedCounts vSpec angleWidths anglePart001=(232780,8216766575418485136949248) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart002 : packedCounts vSpec angleWidths anglePart002=(312,2077842765672118690512896) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 20400682052386951476019200 72699328634621010490580400 8057790363243915=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15672761716498 20593471016978167896211456
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel

def wSpec : Spec := ⟨2,41130,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart000 : packedCounts wSpec angleWidths anglePart000=(12272618436190,477442368733512934704633872384) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart001 : packedCounts wSpec angleWidths anglePart001=(393588,426980247441986490166629367808) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart002 : packedCounts wSpec angleWidths anglePart002=(2180,161921813643430186297013043200) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 20400682052386951476019200 56927500450208681875088400 10144372933907856=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12272618831958 1066344429818929611168276283392
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel

def jSpec : Spec := ⟨3,41130,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart000 : packedCounts jSpec angleWidths anglePart000=(13292002030806,20988091358340659719847994141442048) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart001 : packedCounts jSpec angleWidths anglePart001=(870248,20807016575220604883886758390923264) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(13856,9964581339713559969275861499117568) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 20400682052386951476019200 61655993091899172291618000 11971833078881968=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13292002914910 51759689273274824573010614031482880
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel

def cSpec : Spec := ⟨0,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(32751969170524,6781787720122368) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(128362528,7107243161944064) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 20400682052386951476019200 151923161029244712532509600 7324314756424200=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 32752097533052 13889030882066432
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel

def bSpec : Spec := ⟨0,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(15164731657208,7397514231676928) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(57744214,7256776743321600) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 20400682052386951476019200 70343059398923664121035600 7727871047626800=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15164789401422 14654290974998528
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel

def aSpec : Spec := ⟨0,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(17684901694678,7406310324699136) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(51675392,6729011161989120) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 20400682052386951476019200 82033036690992771990186000 7454194942098600=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17684953370070 14135321486688256
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel

def dcSpec : Spec := ⟨1,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(51595252616198,375711708197848875008) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(286686980,280774174387390644224) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 20400682052386951476019200 239329936595270051214044400 8417085479061840=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 51595539303178 656485882585239519232
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel

def dbSpec : Spec := ⟨1,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(15188123702154,373085405927650099200) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(133954976,282774265203152388096) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 20400682052386951476019200 70451918734952569036374000 8409056554937520=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15188257657130 655859671130802487296
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel

def daSpec : Spec := ⟨1,41130,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(24228959798852,381321610036808515584) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(118607880,287226636384761544704) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 20400682052386951476019200 112388471506640995818573600 8571742190170560=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24229078406732 668548246421570060288
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source194
