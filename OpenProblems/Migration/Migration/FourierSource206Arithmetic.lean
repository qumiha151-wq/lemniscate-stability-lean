import Migration.FourierPackedCounts
import Migration.FourierSource206Angle
import Migration.FourierSource206WitnessC
import Migration.FourierSource206WitnessB
import Migration.FourierSource206WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source206

def vSpec : Spec := ⟨1,41350,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart000 : packedCounts vSpec angleWidths anglePart000=(15067128784458,10246913122560206643920896) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart001 : packedCounts vSpec angleWidths anglePart001=(1220004,8866752374662418963365888) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart002 : packedCounts vSpec angleWidths anglePart002=(188,1725712219530730718363648) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 155473495859136561152000000 532631787424867072871875000 61811037028499375=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15067130004650 20839377716753356325650432
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel

def wSpec : Spec := ⟨2,41350,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart000 : packedCounts wSpec angleWidths anglePart000=(11417032341096,479232853171530378434972745728) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart001 : packedCounts wSpec angleWidths anglePart001=(1716304,455843637886279656514212855808) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart002 : packedCounts wSpec angleWidths anglePart002=(1600,157102223065576162772375306240) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 155473495859136561152000000 403598778006098106062500000 78342870088805200=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 11417034059000 1092178714123386197721560907776
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel

def jSpec : Spec := ⟨3,41350,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart000 : packedCounts jSpec angleWidths anglePart000=(11749488182252,21543467044672062532926080869728256) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart001 : packedCounts jSpec angleWidths anglePart001=(3332140,22788030687617530486614617663471616) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(11104,9978737980261303576123589510823936) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 155473495859136561152000000 415351342334398048710500000 94213240876396016=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 11749491525496 54310235712550896595664288044023808
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel

def cSpec : Spec := ⟨0,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(27291740739633,7195204092166144) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(515848162,7485475161899008) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 155473495859136561152000000 964797105004672281311562500 59000118332937500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 27292256587795 14680679254065152
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel

def bSpec : Spec := ⟨0,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(14122054693103,7010486138699776) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(292186078,7511863440965632) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 155473495859136561152000000 499233155788178314826437500 58363807889562500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14122346879181 14522349579665408
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel

def aSpec : Spec := ⟨0,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(16660394210189,7362329859588096) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(344060028,8066017301364736) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 155473495859136561152000000 588966764204256101525687500 62004917648875000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16660738270217 15428347160952832
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel

def dcSpec : Spec := ⟨1,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(42218488765450,389391603172219289600) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1131761324,315246696260121395200) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 155473495859136561152000000 1492488080917545277690125000 68485315906125000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 42219620526774 704638299432340684800
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel

def dbSpec : Spec := ⟨1,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(13795098215568,389121844591414214656) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(701687120,297486399285864955904) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 155473495859136561152000000 487689530710676840794000000 66732935924100000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13795799902688 686608243877279170560
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel

def daSpec : Spec := ⟨1,41350,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(20893054492726,385359685237071675392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(761441804,301096949180876718080) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 155473495859136561152000000 738608515616468015124375000 66718200673795000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20893815934530 686456634417948393472
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source206
