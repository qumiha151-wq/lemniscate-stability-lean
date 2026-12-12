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
theorem columnW6 : testColumn 6 wMode vChunks6 (codeAt wCodes 6) := by decide +kernel

theorem columnW7 : testColumn 7 wMode vChunks7 (codeAt wCodes 7) := by decide +kernel

theorem columnW8 : testColumn 8 wMode vChunks8 (codeAt wCodes 8) := by decide +kernel

theorem columnW9 : testColumn 9 wMode vChunks9 (codeAt wCodes 9) := by decide +kernel

theorem columnW10 : testColumn 10 wMode vChunks10 (codeAt wCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
