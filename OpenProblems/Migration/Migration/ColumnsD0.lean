import Migration.SecondDigits
import Migration.SecondShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftD0 : testColumn 0 dMode ((words.getD 11 []).take 22) (takeMiddle 2816 (codeAt dCodes 0)) := by
  decide +kernel

private theorem rightD0 : testColumn 0 dMode ((words.getD 11 []).drop 22) (remove (codeAt dCodes 0) (takeMiddle 2816 (codeAt dCodes 0))) := by
  decide +kernel

theorem columnD0 : testColumn 0 dMode (words.getD 11 []) (codeAt dCodes 0) :=
  splitTest 22 (takeMiddle 2816 (codeAt dCodes 0)) leftD0 rightD0

private theorem leftD1 : testColumn 1 dMode ((words.getD 12 []).take 21) (takeMiddle 2688 (codeAt dCodes 1)) := by
  decide +kernel

private theorem rightD1 : testColumn 1 dMode ((words.getD 12 []).drop 21) (remove (codeAt dCodes 1) (takeMiddle 2688 (codeAt dCodes 1))) := by
  decide +kernel

theorem columnD1 : testColumn 1 dMode (words.getD 12 []) (codeAt dCodes 1) :=
  splitTest 21 (takeMiddle 2688 (codeAt dCodes 1)) leftD1 rightD1

private theorem leftD2 : testColumn 2 dMode ((words.getD 13 []).take 21) (takeMiddle 2688 (codeAt dCodes 2)) := by
  decide +kernel

private theorem rightD2 : testColumn 2 dMode ((words.getD 13 []).drop 21) (remove (codeAt dCodes 2) (takeMiddle 2688 (codeAt dCodes 2))) := by
  decide +kernel

theorem columnD2 : testColumn 2 dMode (words.getD 13 []) (codeAt dCodes 2) :=
  splitTest 21 (takeMiddle 2688 (codeAt dCodes 2)) leftD2 rightD2

private theorem leftD3 : testColumn 3 dMode ((words.getD 14 []).take 20) (takeMiddle 2560 (codeAt dCodes 3)) := by
  decide +kernel

private theorem rightD3 : testColumn 3 dMode ((words.getD 14 []).drop 20) (remove (codeAt dCodes 3) (takeMiddle 2560 (codeAt dCodes 3))) := by
  decide +kernel

theorem columnD3 : testColumn 3 dMode (words.getD 14 []) (codeAt dCodes 3) :=
  splitTest 20 (takeMiddle 2560 (codeAt dCodes 3)) leftD3 rightD3

private theorem leftD4 : testColumn 4 dMode ((words.getD 15 []).take 19) (takeMiddle 2432 (codeAt dCodes 4)) := by
  decide +kernel

private theorem rightD4 : testColumn 4 dMode ((words.getD 15 []).drop 19) (remove (codeAt dCodes 4) (takeMiddle 2432 (codeAt dCodes 4))) := by
  decide +kernel

theorem columnD4 : testColumn 4 dMode (words.getD 15 []) (codeAt dCodes 4) :=
  splitTest 19 (takeMiddle 2432 (codeAt dCodes 4)) leftD4 rightD4

private theorem leftD5 : testColumn 5 dMode ((words.getD 16 []).take 19) (takeMiddle 2432 (codeAt dCodes 5)) := by
  decide +kernel

private theorem rightD5 : testColumn 5 dMode ((words.getD 16 []).drop 19) (remove (codeAt dCodes 5) (takeMiddle 2432 (codeAt dCodes 5))) := by
  decide +kernel

theorem columnD5 : testColumn 5 dMode (words.getD 16 []) (codeAt dCodes 5) :=
  splitTest 19 (takeMiddle 2432 (codeAt dCodes 5)) leftD5 rightD5

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
