import Migration.FourierEarly000UnitV2
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := gaussianSquare vSquare
def vFourth : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem vFourthEq : gaussianSquare vSquare=vFourth := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
