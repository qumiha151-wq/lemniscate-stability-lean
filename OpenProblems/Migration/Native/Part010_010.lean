import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P010
def rawL : Nat := angleNat% "packed/p010/l.bin"
def rawR : Nat := angleNat% "packed/p010/r.bin"
def rawQ : Nat := angleNat% "packed/p010/q.bin"
def rawB : Nat := angleNat% "packed/p010/b.bin"
def rawP : Nat := angleNat% "packed/p010/p.bin"
def rawMu : Nat := angleNat% "packed/p010/mu.bin"

def trial := piece 2143 48 2072 2098 224971 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3346426810093527119827968311186877869818693072541948267849575389072696713686479963606536830474496,62151334757387077824619465555337386677087537810884558928012748448120019041980285337931921432881002620608,1863707363544147697155054471869539736646124071860013097608002926847811227736610547314318810188257787865801928192⟩
theorem actual : trial.Checks (limits.errors 703 2143) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P010

end MigrationWitness
