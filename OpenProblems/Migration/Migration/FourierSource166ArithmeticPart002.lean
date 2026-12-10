import Migration.FourierPackedCounts
import Migration.FourierSource166Specs
import Migration.FourierSource166Angle
import Migration.FourierSource166WitnessC
import Migration.FourierSource166WitnessB
import Migration.FourierSource166WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(30581266516,11329367812603904) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart002 : packedCounts bSpec witnessBWidths witnessBPart002=(86850998,7652600929320960) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(20532309592740,5119326138925056) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(37441387288,10863174882426880) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart002 : packedCounts aSpec witnessAWidths witnessAPart002=(111002910,7696581394432000) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(68235117162164,452282049799890403328) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(112862191124,620870572307063504896) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart002 : packedCounts dcSpec witnessCWidths witnessCPart002=(230965344,414359453953245052928) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source166
