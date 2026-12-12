import Migration.ThirdDigits
import Migration.ThirdShape
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem leftQ6 : testColumn 6 qMode ((words.getD 17 []).take 18) (takeMiddle 2304 (codeAt qCodes 6)) := by
  decide +kernel

private theorem rightQ6 : testColumn 6 qMode ((words.getD 17 []).drop 18) (remove (codeAt qCodes 6) (takeMiddle 2304 (codeAt qCodes 6))) := by
  decide +kernel

theorem columnQ6 : testColumn 6 qMode (words.getD 17 []) (codeAt qCodes 6) :=
  splitTest 18 (takeMiddle 2304 (codeAt qCodes 6)) leftQ6 rightQ6

private theorem leftQ7 : testColumn 7 qMode ((words.getD 18 []).take 18) (takeMiddle 2304 (codeAt qCodes 7)) := by
  decide +kernel

private theorem rightQ7 : testColumn 7 qMode ((words.getD 18 []).drop 18) (remove (codeAt qCodes 7) (takeMiddle 2304 (codeAt qCodes 7))) := by
  decide +kernel

theorem columnQ7 : testColumn 7 qMode (words.getD 18 []) (codeAt qCodes 7) :=
  splitTest 18 (takeMiddle 2304 (codeAt qCodes 7)) leftQ7 rightQ7

private theorem leftQ8 : testColumn 8 qMode ((words.getD 19 []).take 17) (takeMiddle 2184 (codeAt qCodes 8)) := by
  decide +kernel

private theorem rightQ8 : testColumn 8 qMode ((words.getD 19 []).drop 17) (remove (codeAt qCodes 8) (takeMiddle 2184 (codeAt qCodes 8))) := by
  decide +kernel

theorem columnQ8 : testColumn 8 qMode (words.getD 19 []) (codeAt qCodes 8) :=
  splitTest 17 (takeMiddle 2184 (codeAt qCodes 8)) leftQ8 rightQ8

theorem columnQ9 : testColumn 9 qMode (words.getD 20 []) (codeAt qCodes 9) := by decide +kernel

theorem columnQ10 : testColumn 10 qMode (words.getD 21 []) (codeAt qCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
