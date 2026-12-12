import Migration.FourierEarly000FieldH
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

private def expr := hWord
def hCached : ℤ×ℤ := (closedInt% (expr.1), closedInt% (expr.2))
theorem hCachedEq : hWord=hCached := by
  apply Prod.ext <;> decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
