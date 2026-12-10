import Migration.FourierPackedCounts
import Migration.FourierSource183Specs
import Migration.FourierSource183Angle
import Migration.FourierSource183WitnessC
import Migration.FourierSource183WitnessB
import Migration.FourierSource183WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(1048436,21356719626813325250678558797332480) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(36555363735229,6693826789900288) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(1084878346,9728478882562048) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(16520677395410,6720215068966912) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(577383304,9702090603495424) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18437155758251,6896136929411072) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(513878332,9913196836028416) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(59532762496424,382655555135812403200) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source183
