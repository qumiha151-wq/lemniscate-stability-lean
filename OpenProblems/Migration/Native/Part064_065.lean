import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P065
def rawL : Nat := angleNat% "packed/p065/l.bin"
def rawR : Nat := angleNat% "packed/p065/r.bin"
def rawQ : Nat := angleNat% "packed/p065/q.bin"
def rawB : Nat := angleNat% "packed/p065/b.bin"
def rawP : Nat := angleNat% "packed/p065/p.bin"
def rawMu : Nat := angleNat% "packed/p065/mu.bin"

def trial := piece 1751 38 1700 1685 10042351 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9241886804468720063395924991422908007715871965418795134616508761150859855885058278238250715263329920,113023187710042857640100349201121583167586591382267795336015075297086867643048233898827864882697417175504224,254152225919830753394734186653195970971023976410463766933444982800111135449775238869004216865052404291174275134003200⟩
theorem actual : trial.Checks (limits.errors 703 1751) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P065

namespace P064
def rawL : Nat := angleNat% "packed/p064/l.bin"
def rawR : Nat := angleNat% "packed/p064/r.bin"
def rawQ : Nat := angleNat% "packed/p064/q.bin"
def rawB : Nat := angleNat% "packed/p064/b.bin"
def rawP : Nat := angleNat% "packed/p064/p.bin"
def rawMu : Nat := angleNat% "packed/p064/mu.bin"

def trial := piece 1783 38 1732 1700 9775424 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6086388731394511770718003095732056547177335085398588105579902531544007899200501261458368985005666048,75495303075727679985464234720921117705730293450501334838220982482927691079144977381733320640663439574133280,175017488773291390483082800065138183364456805924859112706357411390571561856475295048748698600269264318152961778532352⟩
theorem actual : trial.Checks (limits.errors 703 1783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P064

end MigrationWitness
