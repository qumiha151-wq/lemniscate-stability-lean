import Migration.FourierPackedCounts
import Migration.FourierSource169Specs
import Migration.FourierSource169Angle
import Migration.FourierSource169WitnessC
import Migration.FourierSource169WitnessB
import Migration.FourierSource169WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source169

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(25476029154312,432912877043127943168) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(91527115136,590941795430256607232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(257043144,384261475431062962176) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(29034571089330,426670536115871547392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(82217559420,556079008502316531712) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(295377248,384489751637175304192) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source169
