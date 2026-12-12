import Migration.FirstDigits
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem left6 : testColumn 6 uMode ((words.getD 6 []).take 19) (takeMiddle 2431 (codeAt squareCodes 6)) := by
  decide +kernel

private theorem right6 : testColumn 6 uMode ((words.getD 6 []).drop 19) (remove (codeAt squareCodes 6) (takeMiddle 2431 (codeAt squareCodes 6))) := by
  decide +kernel

theorem columnU6 : testColumn 6 uMode (words.getD 6 []) (codeAt squareCodes 6) :=
  splitTest 19 (takeMiddle 2431 (codeAt squareCodes 6)) left6 right6

private theorem left7 : testColumn 7 uMode ((words.getD 7 []).take 18) (takeMiddle 2303 (codeAt squareCodes 7)) := by
  decide +kernel

private theorem right7 : testColumn 7 uMode ((words.getD 7 []).drop 18) (remove (codeAt squareCodes 7) (takeMiddle 2303 (codeAt squareCodes 7))) := by
  decide +kernel

theorem columnU7 : testColumn 7 uMode (words.getD 7 []) (codeAt squareCodes 7) :=
  splitTest 18 (takeMiddle 2303 (codeAt squareCodes 7)) left7 right7

private theorem left8 : testColumn 8 uMode ((words.getD 8 []).take 17) (takeMiddle 2207 (codeAt squareCodes 8)) := by
  decide +kernel

private theorem right8 : testColumn 8 uMode ((words.getD 8 []).drop 17) (remove (codeAt squareCodes 8) (takeMiddle 2207 (codeAt squareCodes 8))) := by
  decide +kernel

theorem columnU8 : testColumn 8 uMode (words.getD 8 []) (codeAt squareCodes 8) :=
  splitTest 17 (takeMiddle 2207 (codeAt squareCodes 8)) left8 right8

private theorem left9 : testColumn 9 uMode ((words.getD 9 []).take 15) (takeMiddle 2258 (codeAt squareCodes 9)) := by
  decide +kernel

private theorem right9 : testColumn 9 uMode ((words.getD 9 []).drop 15) (remove (codeAt squareCodes 9) (takeMiddle 2258 (codeAt squareCodes 9))) := by
  decide +kernel

theorem columnU9 : testColumn 9 uMode (words.getD 9 []) (codeAt squareCodes 9) :=
  splitTest 15 (takeMiddle 2258 (codeAt squareCodes 9)) left9 right9

theorem columnU10 : testColumn 10 uMode (words.getD 10 []) (codeAt squareCodes 10) := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
