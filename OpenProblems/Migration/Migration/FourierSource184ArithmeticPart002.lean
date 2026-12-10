import Migration.FourierPackedCounts
import Migration.FourierSource184Specs
import Migration.FourierSource184Angle
import Migration.FourierSource184WitnessC
import Migration.FourierSource184WitnessB
import Migration.FourierSource184WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1754932612,421002720800453689344) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(18570575029498,373185698980289314816) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(1190849792,409980407003069022208) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(26473987321728,379019215096059527168) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(930901148,410008941528833064960) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source184
