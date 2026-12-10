import Migration.FourierPackedCounts
import Migration.FourierSource166Angle
import Migration.FourierSource166WitnessC
import Migration.FourierSource166WitnessB
import Migration.FourierSource166WitnessA

import Migration.FourierSource166Specs
import Migration.FourierSource166ArithmeticPart000
import Migration.FourierSource166ArithmeticPart001
import Migration.FourierSource166ArithmeticPart002
import Migration.FourierSource166ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source166






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 250986980374115533763641344 1008969936520421359933269336 170737515141406800=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17680186846776 47883020637181107922534400
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 250986980374115533763641344 822242412282419260171205976 204958176258499904=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14408159209016 3191699834586215511001151832064
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 250986980374115533763641344 962745597229955368754450970 233627296237868910=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16870197444770 202015450421845037778785673538437120
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 250986980374115533763641344 2349425474109516906613984014 154083146983364700=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 41168998065574 23749451159961600
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 250986980374115533763641344 1116017564992506540910510218 158363234399569275=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19555983145938 24409158136627200
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 250986980374115533763641344 1173877432349837600311567218 153626604325636212=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20569861982938 23679082415783936
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 250986980374115533763641344 3900484198731740115477948552 173803233579318192=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 68348210318632 1487512076060198961152
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 250986980374115533763641344 1373986639212189926951104110 175046820440840622=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24076376933510 1498155436578000863232
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 250986980374115533763641344 1580199966757173265182772830 173014166765014026=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 27689854431030 1480758770089282502656
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source166
