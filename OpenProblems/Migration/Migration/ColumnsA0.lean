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
theorem columnA0 : testColumn 0 angleMode vChunks0 (codeAt aCodes 0) := by decide +kernel

theorem columnA1 : testColumn 1 angleMode vChunks1 (codeAt aCodes 1) := by decide +kernel

theorem columnA2 : testColumn 2 angleMode vChunks2 (codeAt aCodes 2) := by decide +kernel

theorem columnA3 : testColumn 3 angleMode vChunks3 (codeAt aCodes 3) := by decide +kernel

theorem columnA4 : testColumn 4 angleMode vChunks4 (codeAt aCodes 4) := by decide +kernel

theorem columnA5 : testColumn 5 angleMode vChunks5 (codeAt aCodes 5) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
