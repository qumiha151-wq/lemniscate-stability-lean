import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P000
def rawL : Nat := angleNat% "packed/p000/l.bin"
def rawR : Nat := angleNat% "packed/p000/r.bin"
def rawQ : Nat := angleNat% "packed/p000/q.bin"
def rawB : Nat := angleNat% "packed/p000/b.bin"
def rawP : Nat := angleNat% "packed/p000/p.bin"
def rawMu : Nat := angleNat% "packed/p000/mu.bin"

def trial := piece 1695 100 27 1595 45789 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1112083964792754798905166558165525318495997119745689382847238431419342833485814554020879990206976,266725292852161502245026212796434910119245106428450790460026274130488272054028686328788728465381732384,616005127905532550104581015879782831590829247370130811904786607364420187219171686558126041593387763774164698725376⟩
theorem actual : trial.Checks (limits.errors 703 1695) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P000

end MigrationWitness
