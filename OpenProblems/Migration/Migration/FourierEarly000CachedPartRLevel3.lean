import Migration.FourierEarly000CachedPartRLevel2

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceR000 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceR00)
theorem pieceR000Eq : lowPart 320 19 pieceR00=pieceR000 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR001 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceR00)
theorem pieceR001Eq : highPart 320 19 pieceR00=pieceR001 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR010 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceR01)
theorem pieceR010Eq : lowPart 320 19 pieceR01=pieceR010 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR011 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceR01)
theorem pieceR011Eq : highPart 320 19 pieceR01=pieceR011 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR100 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceR10)
theorem pieceR100Eq : lowPart 320 19 pieceR10=pieceR100 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR101 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceR10)
theorem pieceR101Eq : highPart 320 19 pieceR10=pieceR101 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR110 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceR11)
theorem pieceR110Eq : lowPart 320 19 pieceR11=pieceR110 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceR111 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceR11)
theorem pieceR111Eq : highPart 320 19 pieceR11=pieceR111 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
