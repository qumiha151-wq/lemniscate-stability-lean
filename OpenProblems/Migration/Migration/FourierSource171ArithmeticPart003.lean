import Migration.FourierPackedCounts
import Migration.FourierSource171Specs
import Migration.FourierSource171Angle
import Migration.FourierSource171WitnessC
import Migration.FourierSource171WitnessB
import Migration.FourierSource171WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(25238527001728,416529766761172566016) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(131243168112,556536897920680591360) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(589212100,332921600763318239232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(29112001280498,409663941168316022784) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(119479908648,569081674682721107968) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(615212552,326838750594740518912) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source171
