import Migration.FourierPackedCounts
import Migration.FourierSource164Specs
import Migration.FourierSource164Angle
import Migration.FourierSource164WitnessC
import Migration.FourierSource164WitnessB
import Migration.FourierSource164WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(29694616576,11083077207982080) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart002 : packedCounts bSpec witnessBWidths witnessBPart002=(136424678,7028078324744192) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(20412545085477,5400801115635712) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(37259960508,11487697487003648) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart002 : packedCounts aSpec witnessAWidths witnessAPart002=(160726542,6984097859633152) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(67509631747076,480643644375116546048) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(109387720224,647327425714888638464) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart002 : packedCounts dcSpec witnessCWidths witnessCPart002=(374217708,393055527759689809920) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source164
