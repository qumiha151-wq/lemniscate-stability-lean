import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P039
def rawL : Nat := angleNat% "packed/p039/l.bin"
def rawR : Nat := angleNat% "packed/p039/r.bin"
def rawQ : Nat := angleNat% "packed/p039/q.bin"
def rawB : Nat := angleNat% "packed/p039/b.bin"
def rawP : Nat := angleNat% "packed/p039/p.bin"
def rawMu : Nat := angleNat% "packed/p039/mu.bin"

def trial := piece 2207 40 2111 2094 4980170 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨15819871074499584182413420229446899553634074941609694044896827430245353082766771288869152682923904,300728586871859459068631320355628652719065170511793223162700657287983526121678462706459001275683103374976,2700409549669769105547259654675821614634143905429651727989402078242647224614391215276501563357212941103525197107200⟩
theorem actual : trial.Checks (limits.errors 703 2207) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P039

end MigrationWitness
