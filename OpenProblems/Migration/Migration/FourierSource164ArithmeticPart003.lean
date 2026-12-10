import Migration.FourierPackedCounts
import Migration.FourierSource164Specs
import Migration.FourierSource164Angle
import Migration.FourierSource164WitnessC
import Migration.FourierSource164WitnessB
import Migration.FourierSource164WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(23311470049662,489796823589654102016) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(70858063952,642222595537264181248) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(285637540,404724072919230054400) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(26399470337686,474410556937719513088) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(79216646420,657352649591647895552) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(303572236,406744078089594077184) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source164
