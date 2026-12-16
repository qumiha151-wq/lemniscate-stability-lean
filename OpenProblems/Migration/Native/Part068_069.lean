import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P069
def rawL : Nat := angleNat% "packed/p069/l.bin"
def rawR : Nat := angleNat% "packed/p069/r.bin"
def rawQ : Nat := angleNat% "packed/p069/q.bin"
def rawB : Nat := angleNat% "packed/p069/b.bin"
def rawP : Nat := angleNat% "packed/p069/p.bin"
def rawMu : Nat := angleNat% "packed/p069/mu.bin"

def trial := piece 1695 38 1664 1648 11235243 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨67075956378801159929314619835760780732356170753571642143514786872255488593138584518817044277690941056,779993723209020582087066876994648565568342726738120777199245563263463983762400569441052528515835633183417984,450336256824508656625977599745882884977551858034171022924999912945187553860664370074566302630458326732609927300689408⟩
theorem actual : trial.Checks (limits.errors 703 1695) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P069

namespace P068
def rawL : Nat := angleNat% "packed/p068/l.bin"
def rawR : Nat := angleNat% "packed/p068/r.bin"
def rawQ : Nat := angleNat% "packed/p068/q.bin"
def rawB : Nat := angleNat% "packed/p068/b.bin"
def rawP : Nat := angleNat% "packed/p068/p.bin"
def rawMu : Nat := angleNat% "packed/p068/mu.bin"

def trial := piece 1703 38 1671 1664 10927218 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨65554568449422824906444856781707184612351043208819962235886013381399527288786350990361917464033093760,767464143291242518024867824697475089823769771003994972982285669706995001394605031775182341091579215672878816,297951955688361947308779163145656515617340179387138080338536242403908206462810826415101668005562324299078325932797952⟩
theorem actual : trial.Checks (limits.errors 703 1703) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P068

end MigrationWitness
