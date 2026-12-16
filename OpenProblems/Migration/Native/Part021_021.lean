import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P021
def rawL : Nat := angleNat% "packed/p021/l.bin"
def rawR : Nat := angleNat% "packed/p021/r.bin"
def rawQ : Nat := angleNat% "packed/p021/q.bin"
def rawB : Nat := angleNat% "packed/p021/b.bin"
def rawP : Nat := angleNat% "packed/p021/p.bin"
def rawMu : Nat := angleNat% "packed/p021/mu.bin"

def trial := piece 2199 48 2102 2103 1307515 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨836647540274126423486807533965918084690222961229955212940717116484273327816149265222205398309504,16612529068545782394852151438253639632685741335195497604816249483664349863122204069637466464573561321248,31182214514867622665111554698235503501895060515787271325666322580287765845639224077334145139322314065813749750272⟩
theorem actual : trial.Checks (limits.errors 703 2199) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P021

end MigrationWitness
