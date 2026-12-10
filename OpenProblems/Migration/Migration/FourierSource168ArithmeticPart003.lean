import Migration.FourierPackedCounts
import Migration.FourierSource168Specs
import Migration.FourierSource168Angle
import Migration.FourierSource168WitnessC
import Migration.FourierSource168WitnessB
import Migration.FourierSource168WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(25169480201736,427647148731941257216) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(88652152848,595228096375606476800) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_witnessBPart002 : packedCounts dbSpec witnessBWidths witnessBPart002=(230455132,397660212088071520256) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(28624575932814,437222804294335463424) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(80531862820,596349387129705463808) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_witnessAPart002 : packedCounts daSpec witnessAWidths witnessAPart002=(281742204,403787570487341613056) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source168
