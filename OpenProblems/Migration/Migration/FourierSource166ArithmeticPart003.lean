import Migration.FourierPackedCounts
import Migration.FourierSource166Specs
import Migration.FourierSource166Angle
import Migration.FourierSource166WitnessC
import Migration.FourierSource166WitnessB
import Migration.FourierSource166WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(24007016523570,452162722001951129600) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(69167210288,643186365857521467392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(193199652,402806348718528266240) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(27618022557074,455660857828139073536) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(71613276748,616482729263865266176) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(218597208,408615182997278162944) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source166
