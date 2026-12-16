import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P008
def rawL : Nat := angleNat% "packed/p008/l.bin"
def rawR : Nat := angleNat% "packed/p008/r.bin"
def rawQ : Nat := angleNat% "packed/p008/q.bin"
def rawB : Nat := angleNat% "packed/p008/b.bin"
def rawP : Nat := angleNat% "packed/p008/p.bin"
def rawMu : Nat := angleNat% "packed/p008/mu.bin"

def trial := piece 2087 48 2020 2040 163353 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5757740807901393035111912399677076110160448307874373734212269939501882654209677613057344114232832,109960431016344396749723352171281263481585584717992871996062454872917170540171454288205696108013751668096,1977373163106449431117992103354400841653600289834509923143142356873066545353276642441633123823501445838590929664⟩
theorem actual : trial.Checks (limits.errors 703 2087) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P008

end MigrationWitness
