import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P023
def rawL : Nat := angleNat% "packed/p023/l.bin"
def rawR : Nat := angleNat% "packed/p023/r.bin"
def rawQ : Nat := angleNat% "packed/p023/q.bin"
def rawB : Nat := angleNat% "packed/p023/b.bin"
def rawP : Nat := angleNat% "packed/p023/p.bin"
def rawMu : Nat := angleNat% "packed/p023/mu.bin"

def trial := piece 2215 48 2123 2129 1800625 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3240190795713610217104668829159064761312998481916902799631646989371606816303970711290897517614592,66054657964571707915362167112679610012505907155402867268888313807693648116649201881119673639838950800640,67670222630492299602578203112187757059005859007892752912272446899350768813662587266159716115138120170361270963712⟩
theorem actual : trial.Checks (limits.errors 703 2215) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P023

end MigrationWitness
