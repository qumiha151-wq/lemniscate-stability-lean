import Migration.FourierPackedCounts
import Migration.FourierSource165Specs
import Migration.FourierSource165Angle
import Migration.FourierSource165WitnessC
import Migration.FourierSource165WitnessB
import Migration.FourierSource165WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(34250549830,11443717021892608) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart002 : packedCounts bSpec witnessBWidths witnessBPart002=(150800278,8127589952520192) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(20569424816987,5048957394747392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(43785179306,11373348277714944) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart002 : packedCounts aSpec witnessAWidths witnessAPart002=(179602908,7670193115365376) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(67926957887846,461358738189506838528) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(131785961496,641923387637020753920) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart002 : packedCounts dcSpec witnessCWidths witnessCPart002=(407619304,431243871168722108416) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source165
