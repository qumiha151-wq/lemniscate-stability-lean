import Migration.FourierPackedCounts
import Migration.FourierSource183Specs
import Migration.FourierSource183Angle
import Migration.FourierSource183WitnessC
import Migration.FourierSource183WitnessB
import Migration.FourierSource183WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(2069966452,422730554944992051200) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(18139662557778,384428302131322159104) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(1415192648,423790835997889003520) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(25740207937628,386330527616118816768) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(1146464540,438193593896824471552) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source183
