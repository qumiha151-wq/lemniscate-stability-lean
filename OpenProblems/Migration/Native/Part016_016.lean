import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P016
def rawL : Nat := angleNat% "packed/p016/l.bin"
def rawR : Nat := angleNat% "packed/p016/r.bin"
def rawQ : Nat := angleNat% "packed/p016/q.bin"
def rawB : Nat := angleNat% "packed/p016/b.bin"
def rawP : Nat := angleNat% "packed/p016/p.bin"
def rawMu : Nat := angleNat% "packed/p016/mu.bin"

def trial := piece 2239 48 2150 2137 587525 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨569715449270190989536835823998589957358141643988560926071493001201872018062017797726686952431360,11954901137634536639836923682513708027527317199814618033295282551692464699863609072390594299196527004832,11063612845541003436885538543074799403641052608386592359164313151786205744405491304731786002559900180141463020544⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P016

end MigrationWitness
