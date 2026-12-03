import Migration.FourierPackedCounts
import Migration.FourierSource203Angle
import Migration.FourierSource203WitnessC
import Migration.FourierSource203WitnessB
import Migration.FourierSource203WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source203

def vSpec : Spec := ⟨1,41238,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart000 : packedCounts vSpec angleWidths anglePart000=(15268264388718,10251798483320790082125824) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart001 : packedCounts vSpec angleWidths anglePart001=(349776,8326089835077038073970688) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart002 : packedCounts vSpec angleWidths anglePart002=(1148,3260109293105347590881280) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 308427149961697189102092288 1070736147655328891969088624 128845203041029617=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15268264739642 21837997611503175746977792
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel

def wSpec : Spec := ⟨2,41238,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart000 : packedCounts wSpec angleWidths anglePart000=(11685426628194,468576369431036423869216849920) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart001 : packedCounts wSpec angleWidths anglePart001=(479368,465110250723780058034496077824) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart002 : packedCounts wSpec angleWidths anglePart002=(8524,216846087843587406920236924928) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 308427149961697189102092288 819478141579461278027173392 164610227575267344=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 11685427116086 1150532707998403888823949852672
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel

def jSpec : Spec := ⟨3,41238,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart000 : packedCounts jSpec angleWidths anglePart000=(12246507013102,21445214855548774993035683866607616) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart001 : packedCounts jSpec angleWidths anglePart001=(964108,21716799542906567364327173949227008) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(62388,11679621676869101391498125630242816) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 308427149961697189102092288 858825745043810139600184656 190270147121683760=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12246508039598 54841636075324443748860983446077440
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel

def cSpec : Spec := ⟨0,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(28807082956101,7520659533987840) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(187356232,6816972092211200) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 308427149961697189102092288 2020202437190409367233723576 114308989950033360=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 28807270312333 14337631626199040
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel

def bSpec : Spec := ⟨0,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(14095162306117,7309553301454848) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(78134396,6984097859633152) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 308427149961697189102092288 988474047765585464457328536 113958348876567000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14095240440513 14293651161088000
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel

def aSpec : Spec := ⟨0,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(16626447010543,7494271254921216) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(94626114,7274368929366016) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 308427149961697189102092288 1165989681502108114126471704 117745272470003688=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16626541636657 14768640184287232
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel

def dcSpec : Spec := ⟨1,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(44860330025076,375978863135119376384) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(409046528,260513957407478513664) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 308427149961697189102092288 3146003540912300932905048288 123054892210023264=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 44860739071604 636492820542597890048
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel

def dbSpec : Spec := ⟨1,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(13016829324666,382614037576747581440) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(175387988,274981841579150409728) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 308427149961697189102092288 912859301152333111107063888 127134804063149424=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13017004712654 657595879155897991168
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel

def daSpec : Spec := ⟨1,41238,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(21249546325678,380311290792277704704) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(194327584,291916009496761073664) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 308427149961697189102092288 1490206374708307536236253264 129963536599179024=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 21249740653262 672227300289038778368
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source203
