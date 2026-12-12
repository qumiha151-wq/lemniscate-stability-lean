import Migration.FourierEarly000UnitW
import Migration.FourierResidualShift
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := gaussianSquare wCached
def wSquare : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem wSquareEq : gaussianSquare wCached=wSquare := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
