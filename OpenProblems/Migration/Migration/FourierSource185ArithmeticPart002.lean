import Migration.FourierPackedCounts
import Migration.FourierSource185Specs
import Migration.FourierSource185Angle
import Migration.FourierSource185WitnessC
import Migration.FourierSource185WitnessB
import Migration.FourierSource185WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source185

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1173799704,403427739913989128192) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(17953599371874,369655158347407556608) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(754927960,387959423306343383040) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(26082804336534,376886039392871776256) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(583348208,404977611504502177792) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source185
