import Migration.ThirdDigits
import Migration.ThirdShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftR0 : testColumn 0 rMode ((words.getD 33 []).take 19) (takeMiddle 2431 (codeAt rCodes 0)) := by
  decide +kernel

private theorem rightR0 : testColumn 0 rMode ((words.getD 33 []).drop 19) (remove (codeAt rCodes 0) (takeMiddle 2431 (codeAt rCodes 0))) := by
  decide +kernel

theorem columnR0 : testColumn 0 rMode (words.getD 33 []) (codeAt rCodes 0) :=
  splitTest 19 (takeMiddle 2431 (codeAt rCodes 0)) leftR0 rightR0

private theorem leftR1 : testColumn 1 rMode ((words.getD 34 []).take 19) (takeMiddle 2431 (codeAt rCodes 1)) := by
  decide +kernel

private theorem rightR1 : testColumn 1 rMode ((words.getD 34 []).drop 19) (remove (codeAt rCodes 1) (takeMiddle 2431 (codeAt rCodes 1))) := by
  decide +kernel

theorem columnR1 : testColumn 1 rMode (words.getD 34 []) (codeAt rCodes 1) :=
  splitTest 19 (takeMiddle 2431 (codeAt rCodes 1)) leftR1 rightR1

private theorem leftR2 : testColumn 2 rMode ((words.getD 35 []).take 18) (takeMiddle 2303 (codeAt rCodes 2)) := by
  decide +kernel

private theorem rightR2 : testColumn 2 rMode ((words.getD 35 []).drop 18) (remove (codeAt rCodes 2) (takeMiddle 2303 (codeAt rCodes 2))) := by
  decide +kernel

theorem columnR2 : testColumn 2 rMode (words.getD 35 []) (codeAt rCodes 2) :=
  splitTest 18 (takeMiddle 2303 (codeAt rCodes 2)) leftR2 rightR2

private theorem leftR3 : testColumn 3 rMode ((words.getD 36 []).take 17) (takeMiddle 2175 (codeAt rCodes 3)) := by
  decide +kernel

private theorem rightR3 : testColumn 3 rMode ((words.getD 36 []).drop 17) (remove (codeAt rCodes 3) (takeMiddle 2175 (codeAt rCodes 3))) := by
  decide +kernel

theorem columnR3 : testColumn 3 rMode (words.getD 36 []) (codeAt rCodes 3) :=
  splitTest 17 (takeMiddle 2175 (codeAt rCodes 3)) leftR3 rightR3

private theorem leftR4 : testColumn 4 rMode ((words.getD 37 []).take 17) (takeMiddle 2175 (codeAt rCodes 4)) := by
  decide +kernel

private theorem rightR4 : testColumn 4 rMode ((words.getD 37 []).drop 17) (remove (codeAt rCodes 4) (takeMiddle 2175 (codeAt rCodes 4))) := by
  decide +kernel

theorem columnR4 : testColumn 4 rMode (words.getD 37 []) (codeAt rCodes 4) :=
  splitTest 17 (takeMiddle 2175 (codeAt rCodes 4)) leftR4 rightR4

private theorem leftR5 : testColumn 5 rMode ((words.getD 38 []).take 16) (takeMiddle 2047 (codeAt rCodes 5)) := by
  decide +kernel

private theorem rightR5 : testColumn 5 rMode ((words.getD 38 []).drop 16) (remove (codeAt rCodes 5) (takeMiddle 2047 (codeAt rCodes 5))) := by
  decide +kernel

theorem columnR5 : testColumn 5 rMode (words.getD 38 []) (codeAt rCodes 5) :=
  splitTest 16 (takeMiddle 2047 (codeAt rCodes 5)) leftR5 rightR5

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
