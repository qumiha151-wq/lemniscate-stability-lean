import Migration.FourierPackedCounts
import Migration.FourierSource165Specs
import Migration.FourierSource165Angle
import Migration.FourierSource165WitnessC
import Migration.FourierSource165WitnessB
import Migration.FourierSource165WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(23580284934330,460035242849013334016) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(81284979032,653670464315063271424) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(324170592,416713569920964624384) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(27108344209738,465475309723900182528) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(89024668384,626812684987285897216) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(354704348,430134578285505413120) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source165
