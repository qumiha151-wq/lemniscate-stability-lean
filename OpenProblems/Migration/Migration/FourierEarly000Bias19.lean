import Migration.FourierEarly000Bias18

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def mask19 : ℕ := closedNat% (mask18+(mask18 <<< (320*2^18)))
theorem mask19Eq : bias 320 19=mask19 := by
  rw [bias_double 320 18 (by decide),mask18Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
