import Migration.FourierEarly000CachedPartILevel1

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceI00 : ℤ := closedInt% (lowMask 320 20 mask21 mask20 pieceI0)
theorem pieceI00Eq : lowPart 320 20 pieceI0=pieceI00 := by
  rw [low_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceI01 : ℤ := closedInt% (highMask 320 20 mask21 mask20 pieceI0)
theorem pieceI01Eq : highPart 320 20 pieceI0=pieceI01 := by
  rw [high_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceI10 : ℤ := closedInt% (lowMask 320 20 mask21 mask20 pieceI1)
theorem pieceI10Eq : lowPart 320 20 pieceI1=pieceI10 := by
  rw [low_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
def pieceI11 : ℤ := closedInt% (highMask 320 20 mask21 mask20 pieceI1)
theorem pieceI11Eq : highPart 320 20 pieceI1=pieceI11 := by
  rw [high_mask_eq,mask21Eq,mask20Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
