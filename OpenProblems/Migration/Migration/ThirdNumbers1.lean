import Migration.ThirdGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem tdigit1 : thirdRead 1 = 156996643299280753829560255722466322669904861391918948923473920 := by decide +kernel
theorem tdigit2 : thirdRead 2 = 151096744858716392962920751545864679639532265640001918041137152 := by decide +kernel
theorem tdigit3 : thirdRead 3 = 148466730749153426307194615329560286241035436670294834218811392 := by decide +kernel
theorem tdigit4 : thirdRead 4 = 138390924535597232402620235880629864951577938028264317528416256 := by decide +kernel
theorem tdigit5 : thirdRead 5 = 138550122336141091103387824074918389590584536079164458015383552 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
