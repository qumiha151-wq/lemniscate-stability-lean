import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P036
def rawL : Nat := angleNat% "packed/p036/l.bin"
def rawR : Nat := angleNat% "packed/p036/r.bin"
def rawQ : Nat := angleNat% "packed/p036/q.bin"
def rawB : Nat := angleNat% "packed/p036/b.bin"
def rawP : Nat := angleNat% "packed/p036/p.bin"
def rawMu : Nat := angleNat% "packed/p036/mu.bin"

def trial := piece 2223 44 2127 2122 4646077 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨19253394533541153442028014834874536971693828285444465795850386626906927393067728936372751199338880,376970422120064206403458017436854162745464709045747376129354320323858636795079800559787542750628556115456,1928990730829115522386528147460275905869965315923157518871920210709729144492933731260695457673430397106575627190784⟩
theorem actual : trial.Checks (limits.errors 703 2223) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P036

end MigrationWitness
