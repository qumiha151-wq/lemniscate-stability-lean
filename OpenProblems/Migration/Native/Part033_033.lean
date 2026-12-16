import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P033
def rawL : Nat := angleNat% "packed/p033/l.bin"
def rawR : Nat := angleNat% "packed/p033/r.bin"
def rawQ : Nat := angleNat% "packed/p033/q.bin"
def rawB : Nat := angleNat% "packed/p033/b.bin"
def rawP : Nat := angleNat% "packed/p033/p.bin"
def rawMu : Nat := angleNat% "packed/p033/mu.bin"

def trial := piece 2239 44 2147 2145 4335230 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨15421963827006358117116716698162081444027567344345459152762161310260332407346275070943521251855872,310454156678267941575050356050678948457242605786740091633992031317439199784477182041364683917804434206464,904117108386724298231383527972249854857775471517582839380051963449213238986280173563481444926935129829897444484096⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P033

end MigrationWitness
