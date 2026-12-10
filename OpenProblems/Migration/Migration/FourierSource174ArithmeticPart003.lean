import Migration.FourierPackedCounts
import Migration.FourierSource174Specs
import Migration.FourierSource174Angle
import Migration.FourierSource174WitnessC
import Migration.FourierSource174WitnessB
import Migration.FourierSource174WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(22330387987790,398626075878468091904) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(31134310160,544141654740017610752) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(18430140,154607554860838551552) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(26097583064648,414807104719331262464) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(36763946428,554573856248728387584) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(23586952,151595737425662443520) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source174
