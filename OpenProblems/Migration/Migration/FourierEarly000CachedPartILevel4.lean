import Migration.FourierEarly000CachedPartILevel3

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pieceI0000 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI000)
theorem pieceI0000Eq : lowPart 320 18 pieceI000=pieceI0000 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0000Norm : partitionMass 320 18 0 pieceI0000=104305353603801711640164037165766749978624 := by decide +kernel
def pieceI0001 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI000)
theorem pieceI0001Eq : highPart 320 18 pieceI000=pieceI0001 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0001Norm : partitionMass 320 18 0 pieceI0001=41096532402190428119610183379957539192815750150686244864 := by decide +kernel
def pieceI0010 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI001)
theorem pieceI0010Eq : lowPart 320 18 pieceI001=pieceI0010 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0010Norm : partitionMass 320 18 0 pieceI0010=26817613144536679188294484732603656996490307594053668947078702249803776 := by decide +kernel
def pieceI0011 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI001)
theorem pieceI0011Eq : highPart 320 18 pieceI001=pieceI0011 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0011Norm : partitionMass 320 18 0 pieceI0011=208727775987298650314843143614529236056379094532426176486762113372215693085069279232 := by decide +kernel
def pieceI0100 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI010)
theorem pieceI0100Eq : lowPart 320 18 pieceI010=pieceI0100 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0100Norm : partitionMass 320 18 0 pieceI0100=35543684417124912774029024903241152761138637163545071286862394689951002503377421893395021824 := by decide +kernel
def pieceI0101 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI010)
theorem pieceI0101Eq : highPart 320 18 pieceI010=pieceI0101 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0101Norm : partitionMass 320 18 0 pieceI0101=11940874328062260656592382528760005207169883651612602146920545536846209360623396978688 := by decide +kernel
def pieceI0110 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI011)
theorem pieceI0110Eq : lowPart 320 18 pieceI011=pieceI0110 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0110Norm : partitionMass 320 18 0 pieceI0110=530195065060639803145068838655173575052969496475240552312768241025941504 := by decide +kernel
def pieceI0111 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI011)
theorem pieceI0111Eq : highPart 320 18 pieceI011=pieceI0111 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI0111Norm : partitionMass 320 18 0 pieceI0111=805319146346274767218656682489522927376791924285223469056 := by decide +kernel
def pieceI1000 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI100)
theorem pieceI1000Eq : lowPart 320 18 pieceI100=pieceI1000 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1000Norm : partitionMass 320 18 0 pieceI1000=2341158378465896404827592931315513263390720 := by decide +kernel
def pieceI1001 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI100)
theorem pieceI1001Eq : highPart 320 18 pieceI100=pieceI1001 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1001Norm : partitionMass 320 18 0 pieceI1001=559041879884356516839424 := by decide +kernel
def pieceI1010 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI101)
theorem pieceI1010Eq : lowPart 320 18 pieceI101=pieceI1010 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1010Norm : partitionMass 320 18 0 pieceI1010=0 := by decide +kernel
def pieceI1011 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI101)
theorem pieceI1011Eq : highPart 320 18 pieceI101=pieceI1011 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1011Norm : partitionMass 320 18 0 pieceI1011=0 := by decide +kernel
def pieceI1100 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI110)
theorem pieceI1100Eq : lowPart 320 18 pieceI110=pieceI1100 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1100Norm : partitionMass 320 18 0 pieceI1100=0 := by decide +kernel
def pieceI1101 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI110)
theorem pieceI1101Eq : highPart 320 18 pieceI110=pieceI1101 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1101Norm : partitionMass 320 18 0 pieceI1101=0 := by decide +kernel
def pieceI1110 : ℤ := closedInt% (lowMask 320 18 mask19 mask18 pieceI111)
theorem pieceI1110Eq : lowPart 320 18 pieceI111=pieceI1110 := by
  rw [low_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1110Norm : partitionMass 320 18 0 pieceI1110=0 := by decide +kernel
def pieceI1111 : ℤ := closedInt% (highMask 320 18 mask19 mask18 pieceI111)
theorem pieceI1111Eq : highPart 320 18 pieceI111=pieceI1111 := by
  rw [high_mask_eq,mask19Eq,mask18Eq]
  decide +kernel
theorem pieceI1111Norm : partitionMass 320 18 0 pieceI1111=0 := by decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
