import Migration.ThirdGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem tdigit6 : thirdRead 6 = 137140541946348556292570922001565058236054867280318649479331840 := by decide +kernel
theorem tdigit7 : thirdRead 7 = 103102120229519687243731841023602632528448009640125781966405632 := by decide +kernel
theorem tdigit8 : thirdRead 8 = 71606564223521856142169092052894633782837117667954875636604928 := by decide +kernel
theorem tdigit9 : thirdRead 9 = 6400048572751649901006782714707309545357877458494563046572032 := by decide +kernel
theorem tdigit10 : thirdRead 10 = 6241238138547566341320022336461271627138308829911597056 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
