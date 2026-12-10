import Migration.FourierPackedCounts
import Migration.FourierSource181Specs
import Migration.FourierSource181Angle
import Migration.FourierSource181WitnessC
import Migration.FourierSource181WitnessB
import Migration.FourierSource181WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(1859996680,438432812442656440320) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(18252754940084,399191717436354199552) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(1281097368,446557024695456104448) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(24559725799410,400922700582194511872) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(1142018416,451279822960940023808) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source181
