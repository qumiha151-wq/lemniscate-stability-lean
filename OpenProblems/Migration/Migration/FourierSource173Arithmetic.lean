import Migration.FourierPackedCounts
import Migration.FourierSource173Angle
import Migration.FourierSource173WitnessC
import Migration.FourierSource173WitnessB
import Migration.FourierSource173WitnessA

import Migration.FourierSource173Specs
import Migration.FourierSource173ArithmeticPart000
import Migration.FourierSource173ArithmeticPart001
import Migration.FourierSource173ArithmeticPart002
import Migration.FourierSource173ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source173






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 504203121073976625705517056 1918520239467986263073368350 331364772857512287=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16734805662650 40471466762428625199300608
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 504203121073976625705517056 1561613746594307105000402046 378656856618804402=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13621593367514 2246658190075192440233679388672
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 504203121073976625705517056 1830889691264378523809607462 419287117219207706=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15970424779858 120851283511659091312535887375499264
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 504203121073976625705517056 4422731496650224674038634987 274568827756450905=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 38578457798833 21066642788188160
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 504203121073976625705517056 2132819179763895450982016784 274339542722833827=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18604085457456 21049050602143744
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 504203121073976625705517056 2240062641882079760768613894 275142040340493600=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19539545224946 21110623253299200
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 504203121073976625705517056 7443699407019853552459897632 304857964069303284=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 64929657985888 1136292701854595284992
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 504203121073976625705517056 2692005094136592547194270060 315802561533288984=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 23481734081540 1177086342463689326592
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 504203121073976625705517056 3118376911509000668027817648 307459454083489008=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 27200876239632 1145989198142928584704
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source173
