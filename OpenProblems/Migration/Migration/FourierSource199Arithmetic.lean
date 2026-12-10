import Migration.FourierPackedCounts
import Migration.FourierSource199Angle
import Migration.FourierSource199WitnessC
import Migration.FourierSource199WitnessB
import Migration.FourierSource199WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source199

def vSpec : Spec := ⟨1,41091,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart000 : packedCounts vSpec angleWidths anglePart000=(15509055309552,9558574957119961825280000) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart001 : packedCounts vSpec angleWidths anglePart001=(216128,7469810638092296511291392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart002 : packedCounts vSpec angleWidths anglePart002=(912,2817519877194160063643648) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 1220562269248151403978817536 4304130927137683843411024128 465033866826801465=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15509055526592 19845905472406418400215040
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel

def wSpec : Spec := ⟨2,41091,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart000 : packedCounts wSpec angleWidths anglePart000=(12026707921550,457753767226711953430596812800) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart001 : packedCounts wSpec angleWidths anglePart001=(340960,412135615360496004734151294976) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart002 : packedCounts wSpec angleWidths anglePart002=(6772,197947829918335056492116312064) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 1220562269248151403978817536 3337696929688796777355488088 608936497046648040=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12026708269282 1067837212505543014656864419840
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel

def jSpec : Spec := ⟨3,41091,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart000 : packedCounts jSpec angleWidths anglePart000=(12840083096900,20959513155305245900634264191369216) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart001 : packedCounts jSpec angleWidths anglePart001=(733452,20481188515395137404348551063928832) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(48824,11221863215413709899016428448645120) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 1220562269248151403978817536 3563427962240817862986501984 730839900904751888=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12840083879176 52662564886114093203999243703943168
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel

def cSpec : Spec := ⟨0,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(30855290673205,7476679068876800) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(117933660,6948913487544320) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 1220562269248151403978817536 8563108064612171425055439660 455138915996705760=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 30855408606865 14425592556421120
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel

def bSpec : Spec := ⟨0,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(14537504189383,7476679068876800) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(46842818,7019282231721984) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 1220562269248151403978817536 4034515376855337836587611084 457359105830836032=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14537551032201 14495961300598784
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel

def aSpec : Spec := ⟨0,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(17167727414709,7300757208432640) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(54043450,7423902510743552) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 1220562269248151403978817536 4764466733496848672715411156 464574722791759416=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17167781458159 14724659719176192
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel

def dcSpec : Spec := ⟨1,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(48410707502098,374452512297347710976) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(240534560,260485809909807448064) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 1220562269248151403978817536 13435186836449617744675438872 487523033059362120=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 48410948036658 634938322207155159040
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel

def dbSpec : Spec := ⟨1,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(13889009477984,374177423284171177984) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(101732024,281853490185587654656) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 1220562269248151403978817536 3854557939195570369277770272 503718502300657920=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13889111210008 656030913469758832640
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel

def daSpec : Spec := ⟨1,41091,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(22992096156570,366271266177392050176) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(114778000,300993225651958841344) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 1220562269248151403978817536 6380884122638899308031037880 512343951422929560=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 22992210934570 667264491829350891520
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source199
