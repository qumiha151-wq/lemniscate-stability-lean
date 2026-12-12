import Migration.FourierEarly000FieldW
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := wWord
def wCached : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem wCachedEq : wWord=wCached := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
