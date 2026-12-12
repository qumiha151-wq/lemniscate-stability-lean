import Migration.FourierEarly000Bias20

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def mask21 : ℕ := closedNat% (mask20+(mask20 <<< (320*2^20)))
theorem mask21Eq : bias 320 21=mask21 := by
  rw [bias_double 320 20 (by decide),mask20Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
