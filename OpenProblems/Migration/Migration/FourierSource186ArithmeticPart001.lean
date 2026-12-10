import Migration.FourierPackedCounts
import Migration.FourierSource186Specs
import Migration.FourierSource186Angle
import Migration.FourierSource186WitnessC
import Migration.FourierSource186WitnessB
import Migration.FourierSource186WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(493116,15907306426259125956571083430690816) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(35752324617468,7054466603810816) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(665095720,9323858603540480) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(16179796286596,7072058789855232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(327862136,9147936743096320) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18364081052193,6588273673633792) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(285069128,9420615626784768) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(57695560312050,386936437687860592640) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source186
