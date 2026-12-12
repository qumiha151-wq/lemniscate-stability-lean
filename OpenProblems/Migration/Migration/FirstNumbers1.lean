import Migration.FirstGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem digit1 : firstRead 1 = 624077733963093783234192116975796273890944 := by decide +kernel
theorem digit2 : firstRead 2 = 605444678582898323100501872629741011806302 := by decide +kernel
theorem digit3 : firstRead 3 = 593375628645494763831152273765052258765128 := by decide +kernel
theorem digit4 : firstRead 4 = 571318114793863406118488424410454753538372 := by decide +kernel
theorem digit5 : firstRead 5 = 559903200868897710081367602983423017573768 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
