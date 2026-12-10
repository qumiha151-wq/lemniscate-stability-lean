import Migration.FourierPackedCounts
import Migration.FourierSource182Specs
import Migration.FourierSource182Angle
import Migration.FourierSource182WitnessC
import Migration.FourierSource182WitnessB
import Migration.FourierSource182WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1500221148,419452673288080195584) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(18055283037090,385049429443992354816) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(1022722676,429087139528420884480) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(25101790952508,394252218623175163904) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(874786632,419513120039328808960) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source182
