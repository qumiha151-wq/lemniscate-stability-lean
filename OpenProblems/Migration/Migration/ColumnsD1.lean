import Migration.SecondDigits
import Migration.SecondShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftD6 : testColumn 6 dMode ((words.getD 17 []).take 18) (takeMiddle 2304 (codeAt dCodes 6)) := by
  decide +kernel

private theorem rightD6 : testColumn 6 dMode ((words.getD 17 []).drop 18) (remove (codeAt dCodes 6) (takeMiddle 2304 (codeAt dCodes 6))) := by
  decide +kernel

theorem columnD6 : testColumn 6 dMode (words.getD 17 []) (codeAt dCodes 6) :=
  splitTest 18 (takeMiddle 2304 (codeAt dCodes 6)) leftD6 rightD6

private theorem leftD7 : testColumn 7 dMode ((words.getD 18 []).take 18) (takeMiddle 2304 (codeAt dCodes 7)) := by
  decide +kernel

private theorem rightD7 : testColumn 7 dMode ((words.getD 18 []).drop 18) (remove (codeAt dCodes 7) (takeMiddle 2304 (codeAt dCodes 7))) := by
  decide +kernel

theorem columnD7 : testColumn 7 dMode (words.getD 18 []) (codeAt dCodes 7) :=
  splitTest 18 (takeMiddle 2304 (codeAt dCodes 7)) leftD7 rightD7

private theorem leftD8 : testColumn 8 dMode ((words.getD 19 []).take 17) (takeMiddle 2184 (codeAt dCodes 8)) := by
  decide +kernel

private theorem rightD8 : testColumn 8 dMode ((words.getD 19 []).drop 17) (remove (codeAt dCodes 8) (takeMiddle 2184 (codeAt dCodes 8))) := by
  decide +kernel

theorem columnD8 : testColumn 8 dMode (words.getD 19 []) (codeAt dCodes 8) :=
  splitTest 17 (takeMiddle 2184 (codeAt dCodes 8)) leftD8 rightD8

theorem columnD9 : testColumn 9 dMode (words.getD 20 []) (codeAt dCodes 9) := by decide +kernel

theorem columnD10 : testColumn 10 dMode (words.getD 21 []) (codeAt dCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
