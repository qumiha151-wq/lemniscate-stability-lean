import Migration.FourierPackedCounts
import Migration.FourierSource172Specs
import Migration.FourierSource172Angle
import Migration.FourierSource172WitnessC
import Migration.FourierSource172WitnessB
import Migration.FourierSource172WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(24802338278738,408675436234480287744) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(122225051736,542889654043608612864) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(529374476,268672967004274032640) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(28530619666368,415361997451544231936) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(113074441132,532660747836827107328) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(530152212,275772610341846908928) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source172
