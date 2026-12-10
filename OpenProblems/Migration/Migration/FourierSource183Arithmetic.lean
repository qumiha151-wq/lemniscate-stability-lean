import Migration.FourierPackedCounts
import Migration.FourierSource183Angle
import Migration.FourierSource183WitnessC
import Migration.FourierSource183WitnessB
import Migration.FourierSource183WitnessA

import Migration.FourierSource183Specs
import Migration.FourierSource183ArithmeticPart000
import Migration.FourierSource183ArithmeticPart001
import Migration.FourierSource183ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source183





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 1350951851183804935831552000 4914054588091407852407967000 731033381498653775=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15997787498934 29156603098669442542862336
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 1350951851183804935831552000 3908557381680684768223393000 850804893288367000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12724374403786 1442346867569832907896153702400
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 1350951851183804935831552000 4366166795834564589265470000 976237379963521408=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14214129560940 70345316810061829296036474297253888
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 1350951851183804935831552000 11229076773637367675513037500 573488047430183500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36556448613575 16422305672462336
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 1350951851183804935831552000 5074848497129769810742857000 573488047430183500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16521254778714 16422305672462336
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 1350951851183804935831552000 5663515350319638821376541500 587003566491205500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18437669636583 16809333765439488
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 1350951851183804935831552000 18287367339698907254400438000 661689669216180000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 59534832462876 805386110080804454400
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 1350951851183804935831552000 5572410957349197899556713000 664017230330987800=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18141077750426 808219138129211162624
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 1350951851183804935831552000 7906994683614185761843084000 677413089691754000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25741354402168 824524121512943288320
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source183
