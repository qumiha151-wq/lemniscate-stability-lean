import Migration.FirstGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem digit11 : firstRead 11 = 10206293157686386997305830986063129904 := by decide +kernel
theorem digit12 : firstRead 12 = 5741716305521889017364420348910928 := by decide +kernel
theorem digit13 : firstRead 13 = 12291337496660302700701156468960 := by decide +kernel
theorem digit14 : firstRead 14 = 45112408617682525576798542438 := by decide +kernel
theorem digit15 : firstRead 15 = 236988782496727072441066304 := by decide +kernel
theorem digit16 : firstRead 16 = 1141089752210695367884206 := by decide +kernel
theorem digit17 : firstRead 17 = 2322324953239899741392 := by decide +kernel
theorem digit18 : firstRead 18 = 3542424503013668948 := by decide +kernel
theorem digit19 : firstRead 19 = 88166221546376 := by decide +kernel
theorem digit20 : firstRead 20 = 2086897020 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
