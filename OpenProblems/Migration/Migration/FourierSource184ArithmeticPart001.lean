import Migration.FourierPackedCounts
import Migration.FourierSource184Specs
import Migration.FourierSource184Angle
import Migration.FourierSource184WitnessC
import Migration.FourierSource184WitnessB
import Migration.FourierSource184WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(789596,20587774978485883084541000687812608) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(36914305916652,6693826789900288) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(946534808,9869216370917376) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(16716731484716,6421147906211840) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(491846372,9455799998873600) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18663486883755,6676234603855872) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(428034512,9895604649984000) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(60532568733086,371134942668719652864) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source184
