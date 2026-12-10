import Migration.FourierPackedCounts
import Migration.FourierSource167Specs
import Migration.FourierSource167Angle
import Migration.FourierSource167WitnessC
import Migration.FourierSource167WitnessB
import Migration.FourierSource167WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(24512784621182,453536003228950331392) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(63998952360,607663238634218192896) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(135238964,389922324240807231488) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(27992634977120,444055310286823882752) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(60621713244,618354115646526062592) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(168745568,399313420179409469440) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source167
