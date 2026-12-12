import Migration.FourierEarly000Bias21

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def mask22 : ℕ := closedNat% (mask21+(mask21 <<< (320*2^21)))
theorem mask22Eq : bias 320 22=mask22 := by
  rw [bias_double 320 21 (by decide),mask21Eq]
  decide +kernel
end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
