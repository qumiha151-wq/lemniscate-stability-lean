import Migration.FourierPartitionBias

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def mask18 : ℕ := closedNat% (bias 320 18)
theorem mask18Eq : bias 320 18=mask18 := by
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
