import Migration.FourierEarly000Bias19

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def mask20 : ℕ := closedNat% (mask19+(mask19 <<< (320*2^19)))
theorem mask20Eq : bias 320 20=mask20 := by
  rw [bias_double 320 19 (by decide),mask19Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
