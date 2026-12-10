import Migration.FourierPackedCounts
import Migration.FourierSource181Angle
import Migration.FourierSource181WitnessC
import Migration.FourierSource181WitnessB
import Migration.FourierSource181WitnessA

import Migration.FourierSource181Specs
import Migration.FourierSource181ArithmeticPart000
import Migration.FourierSource181ArithmeticPart001
import Migration.FourierSource181ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source181





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 365195878419155070151032832 1324063976076843635285682536 206727858993161625=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15945675443192 31306034219327114182656000
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 365195878419155070151032832 1047833306209085966462086492 238858217437429576=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12619035123124 1578063902145865631378830262272
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 365195878419155070151032832 1171524626414523463703947620 269388182587308268=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14108647168140 77645857197965865906859737603899392
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 365195878419155070151032832 2998269475529645037209249009 160508451013862839=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36108098106923 17002847811928064
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 365195878419155070151032832 1367608569723350534147171135 161255774376058786=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16470082095845 17082012649127936
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 365195878419155070151032832 1498975360834907335676550401 165407570832702936=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18052129680347 17521817300238336
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 365195878419155070151032832 4853442949506867522133690378 180468195111429038=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 58449914394766 834026382475160190976
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 365195878419155070151032832 1515740842794956683672734116 183004701310914500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18254036037452 845748742131810304000
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 365195878419155070151032832 2039434479563106468590172358 184401182654213090=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24560867817826 852202523543134535680
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source181
