import Migration.FourierPackedCounts
import Migration.FourierSource186Specs
import Migration.FourierSource186Angle
import Migration.FourierSource186WitnessC
import Migration.FourierSource186WitnessB
import Migration.FourierSource186WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1308610484,387194233582155464704) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(17261244520798,377825022322992480256) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(788629440,392122508580638162944) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(25656347168156,382613650548654604288) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(614442420,397495936254788763648) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source186
