import Migration.FourierPackedCounts
import Migration.FourierSource164Angle
import Migration.FourierSource164WitnessC
import Migration.FourierSource164WitnessB
import Migration.FourierSource164WitnessA

import Migration.FourierSource164Specs
import Migration.FourierSource164ArithmeticPart000
import Migration.FourierSource164ArithmeticPart001
import Migration.FourierSource164ArithmeticPart002
import Migration.FourierSource164ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source164






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 849882471629351294888574976 3470872369428929220743388960 643189106245149591=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17961375395340 55464153916993727757287424
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 849882471629351294888574976 2810509303904363228444218256 750217954880414800=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14544070563974 3740194474192234876586740940800
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 849882471629351294888574976 3249859375290808596888379712 835172292740569056=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16817657928248 240722024088101734536995327038193664
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 849882471629351294888574976 8000437937746020398005138584 522909878834303664=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 41401369405761 23802227718094848
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 849882471629351294888574976 3773386465699421019515318800 516532929092421912=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19526851928950 23511956648361984
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 849882471629351294888574976 3951769816806264114708006888 524455806044456816=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20449965772527 23872596462272512
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 849882471629351294888574976 13066832578964010206165793152 577980293511171584=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 67619393685008 1521026597849694994432
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 849882471629351294888574976 4518477355301278945194592176 583952611900338768=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 23382613751154 1536743492046148337664
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 849882471629351294888574976 5116823999804680778438111248 584622841698008688=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 26478990556342 1538507284618961485824
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source164
