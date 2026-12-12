import Migration.ThirdDigits
import Migration.ThirdShape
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
theorem columnF6 : testColumn 6 fMode vChunks6 (codeAt fCodes 6) := by decide +kernel

theorem columnF7 : testColumn 7 fMode vChunks7 (codeAt fCodes 7) := by decide +kernel

theorem columnF8 : testColumn 8 fMode vChunks8 (codeAt fCodes 8) := by decide +kernel

theorem columnF9 : testColumn 9 fMode vChunks9 (codeAt fCodes 9) := by decide +kernel

theorem columnF10 : testColumn 10 fMode vChunks10 (codeAt fCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
