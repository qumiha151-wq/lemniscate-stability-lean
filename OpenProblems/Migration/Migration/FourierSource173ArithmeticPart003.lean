import Migration.FourierPackedCounts
import Migration.FourierSource173Specs
import Migration.FourierSource173Angle
import Migration.FourierSource173WitnessC
import Migration.FourierSource173WitnessB
import Migration.FourierSource173WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(23423452562688,414600924298890706944) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(58195363912,555651870225158111232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(86154940,206833547939640508416) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(27141497278992,407725299858407424000) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(59284705364,537898434203458994176) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(94255276,200365464081062166528) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source173
