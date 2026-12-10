import Migration.FourierPackedCounts
import Migration.FourierSource169Angle
import Migration.FourierSource169WitnessC
import Migration.FourierSource169WitnessB
import Migration.FourierSource169WitnessA

import Migration.FourierSource169Specs
import Migration.FourierSource169ArithmeticPart000
import Migration.FourierSource169ArithmeticPart001
import Migration.FourierSource169ArithmeticPart002
import Migration.FourierSource169ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source169






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 9812676720001588083556352 38482143984687040771653362 6312738621625979=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17247715778374 42625134797558132963803136
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 9812676720001588083556352 31475984179398212505774088 7569009673022292=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14107551522776 2671301452699055559671078191104
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 9812676720001588083556352 37205695632839310091500104 8789659025262240=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16675611002008 162140590534183899756167327215779840
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 9812676720001588083556352 89894053580811033368527830 5921457162659002=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 40290558835410 23344830880940032
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 9812676720001588083556352 44140748969306945570199980 5847829398390823=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19783905303460 23054559811207168
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 9812676720001588083556352 46128512776468793101719912 5937075173261343=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20674822015224 23406403532095488
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 9812676720001588083556352 151289085409542643375665458 6891388740297106=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 67807842165766 1420053712772978966528
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 9812676720001588083556352 57045482770676745777139696 6833456847030252=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25567813312592 1408116147904447512576
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 9812676720001588083556352 64964418146755790469094474 6635085283574942=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 29117084025998 1367239296255363383296
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source169
