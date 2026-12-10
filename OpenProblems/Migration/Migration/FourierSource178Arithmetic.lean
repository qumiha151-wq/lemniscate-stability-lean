import Migration.FourierPackedCounts
import Migration.FourierSource178Angle
import Migration.FourierSource178WitnessC
import Migration.FourierSource178WitnessB
import Migration.FourierSource178WitnessA

import Migration.FourierSource178Specs
import Migration.FourierSource178ArithmeticPart000
import Migration.FourierSource178ArithmeticPart001
import Migration.FourierSource178ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source178






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 206062942358638473324265472 750946428824306768808456540 113898356764745142=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16027614104280 31825396245884507422457856
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 206062942358638473324265472 595581256799950911833337097 132245666818293189=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12711621209354 1678396261265519926604665454592
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 206062942358638473324265472 674278499829261561417817063 154748218306306901=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14391273703766 89206274342468086653534644299890688
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 206062942358638473324265472 1690231921543283945254956623 89583487758708716=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36074990099686 16818129858461696
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 206062942358638473324265472 783209622810657536751959262 92300978496159085=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16716214519884 17328303253749760
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 206062942358638473324265472 843547844735616433241845737 92113565341852163=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18004026405834 17293118881660928
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 206062942358638473324265472 2745559270523237508894501422 102095272627973848=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 58599072849004 870586762579828277248
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 206062942358638473324265472 886201776392048827928810026 105916617808057472=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18914398611332 903172135471202435072
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 206062942358638473324265472 1128517910742293046613869402 102975257455084470=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24086204939364 878090568799585566720
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source178
