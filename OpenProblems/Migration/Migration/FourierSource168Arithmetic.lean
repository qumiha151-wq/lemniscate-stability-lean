import Migration.FourierPackedCounts
import Migration.FourierSource168Angle
import Migration.FourierSource168WitnessC
import Migration.FourierSource168WitnessB
import Migration.FourierSource168WitnessA

import Migration.FourierSource168Specs
import Migration.FourierSource168ArithmeticPart000
import Migration.FourierSource168ArithmeticPart001
import Migration.FourierSource168ArithmeticPart002
import Migration.FourierSource168ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source168






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 2678669800862055237926518784 10603668865512194600433106536 1855910508823865197=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17409920716566 46899751315804376365268992
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 2678669800862055237926518784 8674679216201019301296174080 2167092758872254624=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14242756852480 2924314879704679432674487566336
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 2678669800862055237926518784 10241871177699732150424779488 2499538536388269152=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16815893390728 180110733137222462555208231547830272
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 2678669800862055237926518784 24790107575116132490831402392 1718155433134565516=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 40702309069802 24813778415648768
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 2678669800862055237926518784 12051362631933848574600197632 1605479518519218256=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19786855908992 23186501206540288
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 2678669800862055237926518784 12591738896280582975244676936 1628014701442287708=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20674087303966 23511956648361984
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 2678669800862055237926518784 41494555537876393722984851232 1875441922470296832=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 68128959065592 1446329331480174526464
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 2678669800862055237926518784 15383833142005528256587253936 1841995243264339936=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25258362809716 1420535457195619254272
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 2678669800862055237926518784 17483275786841713693369079048 1863811164226176344=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 28705389537838 1437359761911382540288
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source168
