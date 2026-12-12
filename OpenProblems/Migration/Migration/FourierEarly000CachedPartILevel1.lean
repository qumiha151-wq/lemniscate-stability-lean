import Migration.FourierEarly000CachedPartIRoot
import Migration.FourierEarly000Bias22

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceI0 : ℤ := closedInt% (lowMask 320 21 mask22 mask21 pieceIRoot)
theorem pieceI0Eq : lowPart 320 21 pieceIRoot=pieceI0 := by
  rw [low_mask_eq,mask22Eq,mask21Eq]
  decide +kernel
def pieceI1 : ℤ := closedInt% (highMask 320 21 mask22 mask21 pieceIRoot)
theorem pieceI1Eq : highPart 320 21 pieceIRoot=pieceI1 := by
  rw [high_mask_eq,mask22Eq,mask21Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
