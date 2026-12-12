import Migration.FirstGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem digit0 : firstRead 0 = 667784977807998031418296576905223347989960 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
