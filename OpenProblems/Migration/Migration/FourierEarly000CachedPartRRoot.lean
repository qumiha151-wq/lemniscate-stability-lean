import Migration.FourierEarly000UnitResult
import Migration.FourierIntegerLiteral
import Migration.FourierDigitPartition

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceRRoot : ℤ := closedInt% (composed.1)
theorem pieceRRootEq : residualWord.1=pieceRRoot := by
  rw [composed_eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
