import Migration.FourierPackedCounts
import Migration.FourierSource185Specs
import Migration.FourierSource185Angle
import Migration.FourierSource185WitnessC
import Migration.FourierSource185WitnessB
import Migration.FourierSource185WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source185

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(551492,18695905557244443708948080668704768) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(36356845406102,6904933022433280) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(617168394,9271082045407232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(16460284946048,6948913487544320) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(312420278,9394227347718144) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18503316861422,6359575255056384) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(270061944,9235897673318400) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(59197333127814,368834201393458839552) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source185
