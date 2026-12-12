import Migration.ThirdDigits
import Migration.ThirdShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftQ0 : testColumn 0 qMode ((words.getD 11 []).take 22) (takeMiddle 2816 (codeAt qCodes 0)) := by
  decide +kernel

private theorem rightQ0 : testColumn 0 qMode ((words.getD 11 []).drop 22) (remove (codeAt qCodes 0) (takeMiddle 2816 (codeAt qCodes 0))) := by
  decide +kernel

theorem columnQ0 : testColumn 0 qMode (words.getD 11 []) (codeAt qCodes 0) :=
  splitTest 22 (takeMiddle 2816 (codeAt qCodes 0)) leftQ0 rightQ0

private theorem leftQ1 : testColumn 1 qMode ((words.getD 12 []).take 21) (takeMiddle 2688 (codeAt qCodes 1)) := by
  decide +kernel

private theorem rightQ1 : testColumn 1 qMode ((words.getD 12 []).drop 21) (remove (codeAt qCodes 1) (takeMiddle 2688 (codeAt qCodes 1))) := by
  decide +kernel

theorem columnQ1 : testColumn 1 qMode (words.getD 12 []) (codeAt qCodes 1) :=
  splitTest 21 (takeMiddle 2688 (codeAt qCodes 1)) leftQ1 rightQ1

private theorem leftQ2 : testColumn 2 qMode ((words.getD 13 []).take 21) (takeMiddle 2688 (codeAt qCodes 2)) := by
  decide +kernel

private theorem rightQ2 : testColumn 2 qMode ((words.getD 13 []).drop 21) (remove (codeAt qCodes 2) (takeMiddle 2688 (codeAt qCodes 2))) := by
  decide +kernel

theorem columnQ2 : testColumn 2 qMode (words.getD 13 []) (codeAt qCodes 2) :=
  splitTest 21 (takeMiddle 2688 (codeAt qCodes 2)) leftQ2 rightQ2

private theorem leftQ3 : testColumn 3 qMode ((words.getD 14 []).take 20) (takeMiddle 2560 (codeAt qCodes 3)) := by
  decide +kernel

private theorem rightQ3 : testColumn 3 qMode ((words.getD 14 []).drop 20) (remove (codeAt qCodes 3) (takeMiddle 2560 (codeAt qCodes 3))) := by
  decide +kernel

theorem columnQ3 : testColumn 3 qMode (words.getD 14 []) (codeAt qCodes 3) :=
  splitTest 20 (takeMiddle 2560 (codeAt qCodes 3)) leftQ3 rightQ3

private theorem leftQ4 : testColumn 4 qMode ((words.getD 15 []).take 19) (takeMiddle 2432 (codeAt qCodes 4)) := by
  decide +kernel

private theorem rightQ4 : testColumn 4 qMode ((words.getD 15 []).drop 19) (remove (codeAt qCodes 4) (takeMiddle 2432 (codeAt qCodes 4))) := by
  decide +kernel

theorem columnQ4 : testColumn 4 qMode (words.getD 15 []) (codeAt qCodes 4) :=
  splitTest 19 (takeMiddle 2432 (codeAt qCodes 4)) leftQ4 rightQ4

private theorem leftQ5 : testColumn 5 qMode ((words.getD 16 []).take 19) (takeMiddle 2432 (codeAt qCodes 5)) := by
  decide +kernel

private theorem rightQ5 : testColumn 5 qMode ((words.getD 16 []).drop 19) (remove (codeAt qCodes 5) (takeMiddle 2432 (codeAt qCodes 5))) := by
  decide +kernel

theorem columnQ5 : testColumn 5 qMode (words.getD 16 []) (codeAt qCodes 5) :=
  splitTest 19 (takeMiddle 2432 (codeAt qCodes 5)) leftQ5 rightQ5

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
