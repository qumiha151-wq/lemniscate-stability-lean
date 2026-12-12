import Migration.FourierEarly000CachedPartRLevel1

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceR00 : ℤ := closedInt% (lowMask 320 20 mask21 mask20 pieceR0)
theorem pieceR00Eq : lowPart 320 20 pieceR0=pieceR00 := by
  rw [low_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceR01 : ℤ := closedInt% (highMask 320 20 mask21 mask20 pieceR0)
theorem pieceR01Eq : highPart 320 20 pieceR0=pieceR01 := by
  rw [high_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceR10 : ℤ := closedInt% (lowMask 320 20 mask21 mask20 pieceR1)
theorem pieceR10Eq : lowPart 320 20 pieceR1=pieceR10 := by
  rw [low_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceR11 : ℤ := closedInt% (highMask 320 20 mask21 mask20 pieceR1)
theorem pieceR11Eq : highPart 320 20 pieceR1=pieceR11 := by
  rw [high_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
