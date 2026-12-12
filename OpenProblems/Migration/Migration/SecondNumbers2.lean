import Migration.SecondGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sdigit6 : secondRead 6 = 250323853464426536106459426287374332128942057907801624592 := by decide +kernel
theorem sdigit7 : secondRead 7 = 224117467883482017821072053385239028100007186723987395392 := by decide +kernel
theorem sdigit8 : secondRead 8 = 208723255136982236042525697720049932849031064897517636088 := by decide +kernel
theorem sdigit9 : secondRead 9 = 162586758014865090006114679349257654325755299388464523744 := by decide +kernel
theorem sdigit10 : secondRead 10 = 2683161602641216530703785048530098540230668710911090056 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
