import Migration.FourierPackedCounts
import Migration.FourierSource171Specs
import Migration.FourierSource171Angle
import Migration.FourierSource171WitnessC
import Migration.FourierSource171WitnessB
import Migration.FourierSource171WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(64450764016,11267795161448448) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart002 : packedCounts bSpec witnessBWidths witnessBPart002=(332095776,6825768185233408) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(20432434409649,5611907348168704) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(59080602976,10827990510338048) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart002 : packedCounts aSpec witnessAWidths witnessAPart002=(393507872,6579477580611584) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(67275451892688,421422505543845543936) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(184529098952,563759545823076024320) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart002 : packedCounts dcSpec witnessCWidths witnessCPart002=(612355644,318922020584148697088) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source171
