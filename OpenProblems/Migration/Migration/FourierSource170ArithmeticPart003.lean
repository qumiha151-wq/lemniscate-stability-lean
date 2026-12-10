import Migration.FourierPackedCounts
import Migration.FourierSource170Specs
import Migration.FourierSource170Angle
import Migration.FourierSource170WitnessC
import Migration.FourierSource170WitnessB
import Migration.FourierSource170WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(25452152240940,415305069137504501760) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(94562985988,571369292187192786944) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(303051020,351843017200878223360) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(29216625972124,425877410000245096448) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(85256154548,558902202518724411392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(334619216,345452831542104555520) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source170
