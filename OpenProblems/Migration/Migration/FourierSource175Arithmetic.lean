import Migration.FourierPackedCounts
import Migration.FourierSource175Angle
import Migration.FourierSource175WitnessC
import Migration.FourierSource175WitnessB
import Migration.FourierSource175WitnessA

import Migration.FourierSource175Specs
import Migration.FourierSource175ArithmeticPart000
import Migration.FourierSource175ArithmeticPart001
import Migration.FourierSource175ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source175






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 1860373737503687341668040704 6942654374094195372686897640 1150305489105704811=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16412893942890 37065741177448423621656576
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 1860373737503687341668040704 5591223542748174423887778192 1322429506100102400=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13218022109892 2015079373518973202425551257600
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 1860373737503687341668040704 6465434756618135408593199112 1535892673643655208=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15284715216562 110672730763242246682874993535090688
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 1860373737503687341668040704 15680179696102213342262497956 873072029709785664=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 37068981471681 18155135997837312
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 1860373737503687341668040704 7468807008831479965627661952 884916030112825392=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17656753557152 18401426602459136
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 1860373737503687341668040704 7908638937976507531315908888 859113029234774556=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18696545316438 17864864928104448
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 1860373737503687341668040704 25954776417383348881460708880 957999526858492272=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 61358807409380 942051957344896548864
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 1860373737503687341668040704 8956286772863456781914155128 959994887581090152=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 21173254061678 944014101815360487424
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 1860373737503687341668040704 10693188821018581522659775728 973934396905276224=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25279405336028 957721563745262501888
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source175
