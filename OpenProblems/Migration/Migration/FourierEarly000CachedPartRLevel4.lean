import Migration.FourierEarly000CachedPartRLevel3

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceR0000 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR000)
theorem pieceR0000Eq : lowPart 320 18 pieceR000=pieceR0000 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0000Norm : partitionMass 320 18 0 pieceR0000=106092160208790436946852224811542295609344 := by decide +kernel
def pieceR0001 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR000)
theorem pieceR0001Eq : highPart 320 18 pieceR000=pieceR0001 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0001Norm : partitionMass 320 18 0 pieceR0001=43626982430183316483163814883067757994394224026737180672 := by decide +kernel
def pieceR0010 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR001)
theorem pieceR0010Eq : lowPart 320 18 pieceR001=pieceR0010 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0010Norm : partitionMass 320 18 0 pieceR0010=29119978945136332258185405358575494338192291283711012555468696553783296 := by decide +kernel
def pieceR0011 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR001)
theorem pieceR0011Eq : highPart 320 18 pieceR001=pieceR0011 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0011Norm : partitionMass 320 18 0 pieceR0011=249004561591271118932384554794823430596423575790482275805402785201024732615610990592 := by decide +kernel
def pieceR0100 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR010)
theorem pieceR0100Eq : lowPart 320 18 pieceR010=pieceR0100 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0100Norm : partitionMass 320 18 0 pieceR0100=82635671099478537719879439931927628089505430899414718222451460730296435823426873702268010496 := by decide +kernel
def pieceR0101 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR010)
theorem pieceR0101Eq : highPart 320 18 pieceR010=pieceR0101 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0101Norm : partitionMass 320 18 0 pieceR0101=13229833414553376300488993312773890749379492420608115827779394959472741289897167421440 := by decide +kernel
def pieceR0110 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR011)
theorem pieceR0110Eq : lowPart 320 18 pieceR011=pieceR0110 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0110Norm : partitionMass 320 18 0 pieceR0110=571184605128307071768995673947071974400104035916152033081521749645852672 := by decide +kernel
def pieceR0111 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR011)
theorem pieceR0111Eq : highPart 320 18 pieceR011=pieceR0111 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR0111Norm : partitionMass 320 18 0 pieceR0111=855720954133200124022952149872519492436924267754346774528 := by decide +kernel
def pieceR1000 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR100)
theorem pieceR1000Eq : lowPart 320 18 pieceR100=pieceR1000 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1000Norm : partitionMass 320 18 0 pieceR1000=2377990536657633325038911181214406814990336 := by decide +kernel
def pieceR1001 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR100)
theorem pieceR1001Eq : highPart 320 18 pieceR100=pieceR1001 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1001Norm : partitionMass 320 18 0 pieceR1001=579670913178806945579008 := by decide +kernel
def pieceR1010 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR101)
theorem pieceR1010Eq : lowPart 320 18 pieceR101=pieceR1010 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1010Norm : partitionMass 320 18 0 pieceR1010=0 := by decide +kernel
def pieceR1011 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR101)
theorem pieceR1011Eq : highPart 320 18 pieceR101=pieceR1011 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1011Norm : partitionMass 320 18 0 pieceR1011=0 := by decide +kernel
def pieceR1100 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR110)
theorem pieceR1100Eq : lowPart 320 18 pieceR110=pieceR1100 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1100Norm : partitionMass 320 18 0 pieceR1100=0 := by decide +kernel
def pieceR1101 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR110)
theorem pieceR1101Eq : highPart 320 18 pieceR110=pieceR1101 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1101Norm : partitionMass 320 18 0 pieceR1101=0 := by decide +kernel
def pieceR1110 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceR111)
theorem pieceR1110Eq : lowPart 320 18 pieceR111=pieceR1110 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1110Norm : partitionMass 320 18 0 pieceR1110=0 := by decide +kernel
def pieceR1111 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceR111)
theorem pieceR1111Eq : highPart 320 18 pieceR111=pieceR1111 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceR1111Norm : partitionMass 320 18 0 pieceR1111=0 := by decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
