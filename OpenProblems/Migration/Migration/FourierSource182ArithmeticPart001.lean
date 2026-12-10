import Migration.FourierPackedCounts
import Migration.FourierSource182Specs
import Migration.FourierSource182Angle
import Migration.FourierSource182WitnessC
import Migration.FourierSource182WitnessB
import Migration.FourierSource182WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(957492,23315560012445190187823197568630784) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(36247998518951,6825768185233408) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(778088338,10071526510428160) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(16423861543318,6685030696878080) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(416166920,10045138231361536) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18211960614215,6570681487589376) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(380626924,10458554603405312) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(58821389694446,391526942714290503680) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source182
