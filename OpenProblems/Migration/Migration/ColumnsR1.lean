import Migration.ThirdDigits
import Migration.ThirdShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftR6 : testColumn 6 rMode ((words.getD 39 []).take 15) (takeMiddle 2178 (codeAt rCodes 6)) := by
  decide +kernel

private theorem rightR6 : testColumn 6 rMode ((words.getD 39 []).drop 15) (remove (codeAt rCodes 6) (takeMiddle 2178 (codeAt rCodes 6))) := by
  decide +kernel

theorem columnR6 : testColumn 6 rMode (words.getD 39 []) (codeAt rCodes 6) :=
  splitTest 15 (takeMiddle 2178 (codeAt rCodes 6)) leftR6 rightR6

theorem columnR7 : testColumn 7 rMode (words.getD 40 []) (codeAt rCodes 7) := by decide +kernel

theorem columnR8 : testColumn 8 rMode (words.getD 41 []) (codeAt rCodes 8) := by decide +kernel

theorem columnR9 : testColumn 9 rMode (words.getD 42 []) (codeAt rCodes 9) := by decide +kernel

theorem columnR10 : testColumn 10 rMode (words.getD 43 []) (codeAt rCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
