import Migration.FourierPackedCounts
import Migration.FourierSource187Specs
import Migration.FourierSource187Angle
import Migration.FourierSource187WitnessC
import Migration.FourierSource187WitnessB
import Migration.FourierSource187WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source187

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(885168176,349120028276179337216) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(16614720590490,374196299699796836352) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(497179524,359297213455990259712) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(25246087507822,374207347592632729600) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(392205492,354079019231495585792) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source187
