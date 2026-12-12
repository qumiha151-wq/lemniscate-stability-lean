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
theorem columnA6 : testColumn 6 angleMode vChunks6 (codeAt aCodes 6) := by decide +kernel

theorem columnA7 : testColumn 7 angleMode vChunks7 (codeAt aCodes 7) := by decide +kernel

theorem columnA8 : testColumn 8 angleMode vChunks8 (codeAt aCodes 8) := by decide +kernel

theorem columnA9 : testColumn 9 angleMode vChunks9 (codeAt aCodes 9) := by decide +kernel

theorem columnA10 : testColumn 10 angleMode vChunks10 (codeAt aCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
