import Migration.FourierPackedCounts
import Migration.FourierSource176Angle
import Migration.FourierSource176WitnessC
import Migration.FourierSource176WitnessB
import Migration.FourierSource176WitnessA

import Migration.FourierSource176Specs
import Migration.FourierSource176ArithmeticPart000
import Migration.FourierSource176ArithmeticPart001
import Migration.FourierSource176ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source176






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 111695076505638399901696000 413051528581776187787236000 65593270301726275=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16264099466314 34735180107636711173914624
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 111695076505638399901696000 330830241733150788158880000 78016971104349760=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13026597375120 1927720611026485838675376603136
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 111695076505638399901696000 379804050936568224826852000 89028082699200032=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14954964295498 102642391057824503255375585038303232
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 111695076505638399901696000 929915438414753263209510000 51275574029406000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36615860586615 17759311811837952
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 111695076505638399901696000 438441432265326309927792000 50691454067704000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17263838942808 17557001672327168
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 111695076505638399901696000 467784734176197870479856000 50996212308592000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18419245345944 17662554788593664
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 111695076505638399901696000 1528957397711302067734844000 56505291193143200=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 60203421305606 913165411938105032704
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 111695076505638399901696000 513544269992434304910656000 56825790269019200=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20221048730144 918344903353301991424
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 111695076505638399901696000 629021410681389338891348000 57750528401496800=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24768015808802 933289324660545028096
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source176
