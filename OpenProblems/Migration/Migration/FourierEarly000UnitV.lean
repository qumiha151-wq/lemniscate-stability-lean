import Migration.FourierEarly000FieldV
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := vWord
def vCached : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem vCachedEq : vWord=vCached := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
