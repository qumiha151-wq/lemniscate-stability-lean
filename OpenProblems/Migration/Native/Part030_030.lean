import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P030
def rawL : Nat := angleNat% "packed/p030/l.bin"
def rawR : Nat := angleNat% "packed/p030/r.bin"
def rawQ : Nat := angleNat% "packed/p030/q.bin"
def rawB : Nat := angleNat% "packed/p030/b.bin"
def rawP : Nat := angleNat% "packed/p030/p.bin"
def rawMu : Nat := angleNat% "packed/p030/mu.bin"

def trial := piece 2255 46 2159 2160 3654856 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6456467798151966997794891559476018504013426967070907314702656299684618047663649223477174043763840,132634846559200037182601363308997724816797074852430523956146043877593415905353331438867863159553635895616,396139082514000464104370116956233167566697535991133261347167284934884357465045667692502807567083614840868045838336⟩
theorem actual : trial.Checks (limits.errors 703 2255) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P030

end MigrationWitness
