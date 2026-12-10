import Migration.FourierPackedCounts
import Migration.FourierSource174Angle
import Migration.FourierSource174WitnessC
import Migration.FourierSource174WitnessB
import Migration.FourierSource174WitnessA

import Migration.FourierSource174Specs
import Migration.FourierSource174ArithmeticPart000
import Migration.FourierSource174ArithmeticPart001
import Migration.FourierSource174ArithmeticPart002
import Migration.FourierSource174ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source174






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 970893980044464961431273472 3661401618225705289440231572 623410450003010807=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16585760076554 39044736920886381603979264
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 970893980044464961431273472 2965945367329922926935505068 726107115848836684=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13435417195926 2181472692025524124623717793792
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 970893980044464961431273472 3455569210226569522302863428 824561590208561500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15653361150946 118831848653033638225039094448128000
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 970893980044464961431273472 8364541853650986516323270940 506192895100402474=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 37890485338830 20169441299922944
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 970893980044464961431273472 4003175370098017707816791546 509504231091028744=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18133958837597 20301382695256064
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 970893980044464961431273472 4218002832647662331921416122 507738185229361400=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19107104404029 20231013951078400
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 970893980044464961431273472 13951656421722793993332147896 574117987630492208=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 63199520350172 1097336037312259162112
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 970893980044464961431273472 4936438307918638871392061620 574138521977244172=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 22361540728090 1097375285479324254208
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 970893980044464961431273472 5769312130241007446809799704 586486604266456912=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 26134370598028 1120976698393722093568
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source174
