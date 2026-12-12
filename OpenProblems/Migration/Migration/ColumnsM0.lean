import Migration.SecondDigits
import Migration.SecondShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
theorem columnM0 : testColumn 0 qMode (words.getD 22 []) (codeAt mCodes 0) := by decide +kernel

theorem columnM1 : testColumn 1 qMode (words.getD 23 []) (codeAt mCodes 1) := by decide +kernel

theorem columnM2 : testColumn 2 qMode (words.getD 24 []) (codeAt mCodes 2) := by decide +kernel

theorem columnM3 : testColumn 3 qMode (words.getD 25 []) (codeAt mCodes 3) := by decide +kernel

theorem columnM4 : testColumn 4 qMode (words.getD 26 []) (codeAt mCodes 4) := by decide +kernel

theorem columnM5 : testColumn 5 qMode (words.getD 27 []) (codeAt mCodes 5) := by decide +kernel

theorem columnM6 : testColumn 6 qMode (words.getD 28 []) (codeAt mCodes 6) := by decide +kernel

theorem columnM7 : testColumn 7 qMode (words.getD 29 []) (codeAt mCodes 7) := by decide +kernel

theorem columnM8 : testColumn 8 qMode (words.getD 30 []) (codeAt mCodes 8) := by decide +kernel

theorem columnM9 : testColumn 9 qMode (words.getD 31 []) (codeAt mCodes 9) := by decide +kernel

theorem columnM10 : testColumn 10 qMode (words.getD 32 []) (codeAt mCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
