import Migration.SecondDigits
import Migration.SecondShape
import Migration.EnergySplit
import Migration.ColumnsV0
import Migration.ColumnsV1
import Migration.ColumnsV2

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
theorem columnW0 : testColumn 0 wMode vChunks0 (codeAt wCodes 0) := by decide +kernel

theorem columnW1 : testColumn 1 wMode vChunks1 (codeAt wCodes 1) := by decide +kernel

theorem columnW2 : testColumn 2 wMode vChunks2 (codeAt wCodes 2) := by decide +kernel

theorem columnW3 : testColumn 3 wMode vChunks3 (codeAt wCodes 3) := by decide +kernel

theorem columnW4 : testColumn 4 wMode vChunks4 (codeAt wCodes 4) := by decide +kernel

theorem columnW5 : testColumn 5 wMode vChunks5 (codeAt wCodes 5) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
