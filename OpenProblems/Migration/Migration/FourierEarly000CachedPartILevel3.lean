import Migration.FourierEarly000CachedPartILevel2

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceI000 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceI00)
theorem pieceI000Eq : lowPart 320 19 pieceI00=pieceI000 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI001 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceI00)
theorem pieceI001Eq : highPart 320 19 pieceI00=pieceI001 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI010 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceI01)
theorem pieceI010Eq : lowPart 320 19 pieceI01=pieceI010 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI011 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceI01)
theorem pieceI011Eq : highPart 320 19 pieceI01=pieceI011 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI100 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceI10)
theorem pieceI100Eq : lowPart 320 19 pieceI10=pieceI100 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI101 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceI10)
theorem pieceI101Eq : highPart 320 19 pieceI10=pieceI101 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI110 : ℤ := closedInt% (lowMask 320 19 mask20 mask19 pieceI11)
theorem pieceI110Eq : lowPart 320 19 pieceI11=pieceI110 := by
  rw [low_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
def pieceI111 : ℤ := closedInt% (highMask 320 19 mask20 mask19 pieceI11)
theorem pieceI111Eq : highPart 320 19 pieceI11=pieceI111 := by
  rw [high_mask_eq,mask20Eq,mask19Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
