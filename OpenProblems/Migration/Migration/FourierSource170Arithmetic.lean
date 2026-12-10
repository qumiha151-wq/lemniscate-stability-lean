import Migration.FourierPackedCounts
import Migration.FourierSource170Angle
import Migration.FourierSource170WitnessC
import Migration.FourierSource170WitnessB
import Migration.FourierSource170WitnessA

import Migration.FourierSource170Specs
import Migration.FourierSource170ArithmeticPart000
import Migration.FourierSource170ArithmeticPart001
import Migration.FourierSource170ArithmeticPart002
import Migration.FourierSource170ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source170






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 147816198535609374738481152 575675353265214794492503584 90042289586928333=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17128345905518 39557739648597145589645312
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 147816198535609374738481152 471146039659322062453154880 110709683488010880=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14018234919260 2491597853938184320617241640960
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 147816198535609374738481152 557160931896185891499347232 128604283834273376=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16577477414014 148270644417096468150551987382910976
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 147816198535609374738481152 1339435750316070152445707808 91081778471448480=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 39852876659566 23837412090183680
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 147816198535609374738481152 660718515577983719072098896 87855265285744032=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19658676052067 22992987160051712
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 147816198535609374738481152 692890501858871652983178288 86510884791700512=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20615904646901 22641143439163392
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 147816198535609374738481152 2263565261818066425769375776 99081582465858912=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 67348946874702 1328397156844176408576
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 147816198535609374738481152 858622826346164194544207424 99836422668528768=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25547018277948 1338517378525575512064
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 147816198535609374738481152 984833215635180359536326144 99218471618920320=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 29302216745888 1330232444061074063360
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source170
