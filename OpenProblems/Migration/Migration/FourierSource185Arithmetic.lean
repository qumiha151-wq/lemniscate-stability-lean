import Migration.FourierPackedCounts
import Migration.FourierSource185Angle
import Migration.FourierSource185WitnessC
import Migration.FourierSource185WitnessB
import Migration.FourierSource185WitnessA

import Migration.FourierSource185Specs
import Migration.FourierSource185ArithmeticPart000
import Migration.FourierSource185ArithmeticPart001
import Migration.FourierSource185ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source185





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 1278302803028412220439527424 4630272095239499931958006112 633146891665253813=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15930616740952 26200421712404187183054848
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 1278302803028412220439527424 3678234543557518324711678432 765788402242476016=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12655097495672 1322362620904929421396640006144
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 1278302803028412220439527424 4083314408675857161246440048 897907701052314336=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14048789258908 64701068605956825003286894787690496
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 1278302803028412220439527424 10567383997108397432743106176 534509775836625084=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36357462574496 16176015067840512
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 1278302803028412220439527424 4784312239484421691649085656 540032171563050248=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16460597366326 16343140835262464
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 1278302803028412220439527424 5378112071006997208652735896 515326716997463988=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18503586923366 15595472928374784
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 1278302803028412220439527424 17206188508803993104599961208 611520140102423752=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 59198506927518 772261941307447967744
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 1278302803028412220439527424 5218476287164555221106243304 599921542594957784=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17954354299834 757614581653750939648
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 1278302803028412220439527424 7581199404258419666015139352 619123310062752984=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 26083387684742 781863650897373954048
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source185
