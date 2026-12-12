import Migration.FourierEarly000UnitV
import Migration.FourierResidualShift
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := gaussianSquare vCached
def vSquare : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem vSquareEq : gaussianSquare vCached=vSquare := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
