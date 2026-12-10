import Migration.FourierPackedCounts
import Migration.FourierSource186Angle
import Migration.FourierSource186WitnessC
import Migration.FourierSource186WitnessB
import Migration.FourierSource186WitnessA

import Migration.FourierSource186Specs
import Migration.FourierSource186ArithmeticPart000
import Migration.FourierSource186ArithmeticPart001
import Migration.FourierSource186ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source186





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 318130454879134021566070784 1148305043025659473591474288 160320850078418451=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15874930899278 26617430970662286444724224
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 318130454879134021566070784 908222900265673374870801280 188543799972932448=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12555876045680 1304278077743757932701031596032
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 318130454879134021566070784 1000879011998910207706261216 213201874391856256=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13836815618396 61451256452214728192889707995070464
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 318130454879134021566070784 2586174305348662950772751648 134686821862703152=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 35752989713188 16378325207351296
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 318130454879134021566070784 1170381041319381505818696672 133384801028369824=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16180124148732 16219995532951552
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 318130454879134021566070784 1328377072182503946233427016 131648773249258720=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18364366121321 16008889300418560
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 318130454879134021566070784 4173473634052132333198134064 152787589846448208=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 57696868922534 774130671270016057344
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 318130454879134021566070784 1248640378031247058021918448 151961977377792400=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17262033150238 769947530903630643200
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 318130454879134021566070784 1855883253481129468895226496 153967628473194752=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25656961610576 780109586803443367936
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source186
