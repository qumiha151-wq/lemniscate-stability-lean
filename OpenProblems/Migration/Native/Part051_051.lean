import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P051
def rawL : Nat := angleNat% "packed/p051/l.bin"
def rawR : Nat := angleNat% "packed/p051/r.bin"
def rawQ : Nat := angleNat% "packed/p051/q.bin"
def rawB : Nat := angleNat% "packed/p051/b.bin"
def rawP : Nat := angleNat% "packed/p051/p.bin"
def rawMu : Nat := angleNat% "packed/p051/mu.bin"

def trial := piece 2151 38 2056 2048 6825474 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨207642405455795707003669480955149944090960006339771326900061158877647014522602940564613958675744512,3798810159615754985879441796441289153210127763607243906857028417930987994038453395300227995675332477249984,37905202390625467107715281659013824710696919273487440056626852121201854514223460499304542540745928721832920407806464⟩
theorem actual : trial.Checks (limits.errors 703 2151) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P051

end MigrationWitness
