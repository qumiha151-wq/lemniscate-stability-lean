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
theorem columnF0 : testColumn 0 fMode vChunks0 (codeAt fCodes 0) := by decide +kernel

theorem columnF1 : testColumn 1 fMode vChunks1 (codeAt fCodes 1) := by decide +kernel

theorem columnF2 : testColumn 2 fMode vChunks2 (codeAt fCodes 2) := by decide +kernel

theorem columnF3 : testColumn 3 fMode vChunks3 (codeAt fCodes 3) := by decide +kernel

theorem columnF4 : testColumn 4 fMode vChunks4 (codeAt fCodes 4) := by decide +kernel

theorem columnF5 : testColumn 5 fMode vChunks5 (codeAt fCodes 5) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
