import Migration.FourierPackedCounts
import Migration.FourierSource177Angle
import Migration.FourierSource177WitnessC
import Migration.FourierSource177WitnessB
import Migration.FourierSource177WitnessA

import Migration.FourierSource177Specs
import Migration.FourierSource177ArithmeticPart000
import Migration.FourierSource177ArithmeticPart001
import Migration.FourierSource177ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source177






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 107539392920667238195789824 394901088123212507885401836 61165598524670115=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16150299027006 33219656214977320310538240
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 107539392920667238195789824 314807748328720986199656264 72405961434200352=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12874715781844 1811832920936398090156845826048
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 107539392920667238195789824 359108306851028499824722488 83599879254200728=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14686479002348 96384098574703835563031759083798528
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 107539392920667238195789824 889919879672019031758317808 49514544722194650=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36395119180568 17812088369971200
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 107539392920667238195789824 415623503436914043973670850 48487576387215798=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16997785179725 17442652463038464
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 107539392920667238195789824 445985483630983674296832396 48903254046612000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18239501330766 17592186044416000
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 107539392920667238195789824 1454280222391886983910004216 54454610830818744=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 59475805884236 902552820153694814208
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 107539392920667238195789824 477966273691628735935728156 53878438919976300=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19547422068726 893003113065716121600
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 107539392920667238195789824 598056236449529739930149472 55580453449069248=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24458750163312 921212992628495220736
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source177
