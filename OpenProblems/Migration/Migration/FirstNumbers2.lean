import Migration.FirstGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem digit6 : firstRead 6 = 539233137271036522295023829822534713205316 := by decide +kernel
theorem digit7 : firstRead 7 = 524313225503614825304885163879129295091600 := by decide +kernel
theorem digit8 : firstRead 8 = 514819143557202032026115387568644307904318 := by decide +kernel
theorem digit9 : firstRead 9 = 472821799620557732862961690520665413597496 := by decide +kernel
theorem digit10 : firstRead 10 = 192491839147299199617724061988029564148066 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
