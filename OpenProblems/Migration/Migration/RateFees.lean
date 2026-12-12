import Migration.MomentRawFacts

/-! An exact temporal cost for the input coefficients. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def price (a : Raw) := if a.time=0 then 0 else 3^a.time * cost2 a.re a.im
def rateFee (l : List Raw) := (l.map price).sum

theorem rateFee_append (l r : List Raw) : rateFee (l++r)=rateFee l+rateFee r := by
  simp [rateFee]

private theorem fee0 : rateFee angleT0=0 := by decide +kernel
private theorem fee1 : rateFee angleT1=650634420514857 := by decide +kernel
private theorem fee2 : rateFee angleT2=5066350758702 := by decide +kernel
private theorem fee3 : rateFee angleT3=173039310207 := by decide +kernel
private theorem fee4 : rateFee angleT4=14147979048 := by decide +kernel
private theorem fee5 : rateFee angleT5=1806676083 := by decide +kernel
private theorem fee6 : rateFee angleT6=327480651 := by decide +kernel
private theorem fee7 : rateFee angleT7=80426925 := by decide +kernel
private theorem fee8 : rateFee angleT8=23265306 := by decide +kernel
private theorem fee9 : rateFee angleT9=2302911 := by decide +kernel
private theorem fee10 : rateFee angleT10=1121931 := by decide +kernel

theorem feeTotal : rateFee angle=655890199836621 := by
  simp only [angle,angleBins,List.flatten_cons,List.flatten_nil,rateFee_append,
    fee0,fee1,fee2,fee3,fee4,fee5,fee6,fee7,fee8,fee9,fee10]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.feeTotal
