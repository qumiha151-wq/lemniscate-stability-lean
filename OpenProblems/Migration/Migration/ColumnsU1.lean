import Migration.FirstDigits
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem left1 : testColumn 1 uMode ((words.getD 1 []).take 22) (takeMiddle 2815 (codeAt squareCodes 1)) := by
  decide +kernel

private theorem right1 : testColumn 1 uMode ((words.getD 1 []).drop 22) (remove (codeAt squareCodes 1) (takeMiddle 2815 (codeAt squareCodes 1))) := by
  decide +kernel

theorem columnU1 : testColumn 1 uMode (words.getD 1 []) (codeAt squareCodes 1) :=
  splitTest 22 (takeMiddle 2815 (codeAt squareCodes 1)) left1 right1

private theorem left2 : testColumn 2 uMode ((words.getD 2 []).take 21) (takeMiddle 2687 (codeAt squareCodes 2)) := by
  decide +kernel

private theorem right2 : testColumn 2 uMode ((words.getD 2 []).drop 21) (remove (codeAt squareCodes 2) (takeMiddle 2687 (codeAt squareCodes 2))) := by
  decide +kernel

theorem columnU2 : testColumn 2 uMode (words.getD 2 []) (codeAt squareCodes 2) :=
  splitTest 21 (takeMiddle 2687 (codeAt squareCodes 2)) left2 right2

private theorem left3 : testColumn 3 uMode ((words.getD 3 []).take 20) (takeMiddle 2559 (codeAt squareCodes 3)) := by
  decide +kernel

private theorem right3 : testColumn 3 uMode ((words.getD 3 []).drop 20) (remove (codeAt squareCodes 3) (takeMiddle 2559 (codeAt squareCodes 3))) := by
  decide +kernel

theorem columnU3 : testColumn 3 uMode (words.getD 3 []) (codeAt squareCodes 3) :=
  splitTest 20 (takeMiddle 2559 (codeAt squareCodes 3)) left3 right3

private theorem left4 : testColumn 4 uMode ((words.getD 4 []).take 20) (takeMiddle 2559 (codeAt squareCodes 4)) := by
  decide +kernel

private theorem right4 : testColumn 4 uMode ((words.getD 4 []).drop 20) (remove (codeAt squareCodes 4) (takeMiddle 2559 (codeAt squareCodes 4))) := by
  decide +kernel

theorem columnU4 : testColumn 4 uMode (words.getD 4 []) (codeAt squareCodes 4) :=
  splitTest 20 (takeMiddle 2559 (codeAt squareCodes 4)) left4 right4

private theorem left5 : testColumn 5 uMode ((words.getD 5 []).take 19) (takeMiddle 2431 (codeAt squareCodes 5)) := by
  decide +kernel

private theorem right5 : testColumn 5 uMode ((words.getD 5 []).drop 19) (remove (codeAt squareCodes 5) (takeMiddle 2431 (codeAt squareCodes 5))) := by
  decide +kernel

theorem columnU5 : testColumn 5 uMode (words.getD 5 []) (codeAt squareCodes 5) :=
  splitTest 19 (takeMiddle 2431 (codeAt squareCodes 5)) left5 right5

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
