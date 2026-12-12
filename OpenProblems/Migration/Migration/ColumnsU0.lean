import Migration.FirstDigits
import Migration.EnergySplit

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem left0 : testColumn 0 uMode ((words.getD 0 []).take 22) (takeMiddle 2815 (codeAt squareCodes 0)) := by
  decide +kernel

private theorem right0 : testColumn 0 uMode ((words.getD 0 []).drop 22) (remove (codeAt squareCodes 0) (takeMiddle 2815 (codeAt squareCodes 0))) := by
  decide +kernel

theorem columnU0 : testColumn 0 uMode (words.getD 0 []) (codeAt squareCodes 0) :=
  splitTest 22 (takeMiddle 2815 (codeAt squareCodes 0)) left0 right0

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
