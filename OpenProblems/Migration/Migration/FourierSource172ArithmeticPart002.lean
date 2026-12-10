import Migration.FourierPackedCounts
import Migration.FourierSource172Specs
import Migration.FourierSource172Angle
import Migration.FourierSource172WitnessC
import Migration.FourierSource172WitnessB
import Migration.FourierSource172WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(58161044824,11118261580070912) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart002 : packedCounts bSpec witnessBWidths witnessBPart002=(284658094,6007731534168064) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(20075398269265,5620703441190912) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(52809549094,10907155347537920) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart002 : packedCounts aSpec witnessAWidths witnessAPart002=(315262844,5400801115635712) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(66869687322476,422477649678417526784) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(168640359436,554897904315666530304) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart002 : packedCounts dcSpec witnessCWidths witnessCPart002=(582638324,274960343927804133376) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source172
