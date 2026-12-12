import Migration.SecondGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sdigit1 : secondRead 1 = 461581378419864189264143698767025163786199548670298226432 := by decide +kernel
theorem sdigit2 : secondRead 2 = 378321219485308556478589245680626906815055967373109883000 := by decide +kernel
theorem sdigit3 : secondRead 3 = 355563074919897079986432710424669635470638734022543792160 := by decide +kernel
theorem sdigit4 : secondRead 4 = 314179106625600323370405171227901366286289910576162985104 := by decide +kernel
theorem sdigit5 : secondRead 5 = 280924264261306897317116774260350419088357511637296418080 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
