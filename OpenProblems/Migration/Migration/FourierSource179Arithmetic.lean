import Migration.FourierPackedCounts
import Migration.FourierSource179Angle
import Migration.FourierSource179WitnessC
import Migration.FourierSource179WitnessB
import Migration.FourierSource179WitnessA

import Migration.FourierSource179Specs
import Migration.FourierSource179ArithmeticPart000
import Migration.FourierSource179ArithmeticPart001
import Migration.FourierSource179ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source179






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 3092780672437917243670528 11220003819505890848808256 1656433822918591=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15955253178058 30426894246230681716785152
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 3092780672437917243670528 8872816894485899776775744 1947756719184448=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12617468071442 1603434921306840211774762909696
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 3092780672437917243670528 9986447571934414603970624 2275389076181056=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14201091365282 83947039912852692477828206786772992
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 3092780672437917243670528 25261958715366655683409856 1347363597322112=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 35923423339358 16853314230550528
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 3092780672437917243670528 11646477016508839477589760 1356505417136928=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16561713562680 16967663439839232
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 3092780672437917243670528 12589320090167523899178560 1336815343689632=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17902470677330 16721372835217408
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 3092780672437917243670528 40861059921813887527431808 1555307925292288=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 58105912142644 871866488561443274752
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 3092780672437917243670528 13047288793831664759379328 1536468440523008=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18553718817004 861305547435259461632
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 3092780672437917243670528 16894917951404184142603392 1555261730393600=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24025187305956 871840592863585894400
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source179
