import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P042
def rawL : Nat := angleNat% "packed/p042/l.bin"
def rawR : Nat := angleNat% "packed/p042/r.bin"
def rawQ : Nat := angleNat% "packed/p042/q.bin"
def rawB : Nat := angleNat% "packed/p042/b.bin"
def rawP : Nat := angleNat% "packed/p042/p.bin"
def rawMu : Nat := angleNat% "packed/p042/mu.bin"

def trial := piece 2175 40 2075 2083 5364078 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨37949695088232528274986144952675035979112001692595612171574937778841058233433905494560165347060608,718896160438332554881013453865650153842959434079656028051695356818347801067247884961879812637933411881888,3679471926126057082433035531787287705581721789124704485395674227494656141245488689334475821266121724825570404109312⟩
theorem actual : trial.Checks (limits.errors 703 2175) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P042

end MigrationWitness
