import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P055
def rawL : Nat := angleNat% "packed/p055/l.bin"
def rawR : Nat := angleNat% "packed/p055/r.bin"
def rawQ : Nat := angleNat% "packed/p055/q.bin"
def rawB : Nat := angleNat% "packed/p055/b.bin"
def rawP : Nat := angleNat% "packed/p055/p.bin"
def rawMu : Nat := angleNat% "packed/p055/mu.bin"

def trial := piece 2095 38 1999 1981 7621631 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨265909358127100649472587517664875209123593880077965100446962116287271440671172787719847138461302912,4512556334433170160668681217000529966416913030756860404313334923042481442993518268148326387550130259717152,72121044880883909006541291065667291369367654419826537766473902410447863656398254206006047540943105689156562185949952⟩
theorem actual : trial.Checks (limits.errors 703 2095) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P055

end MigrationWitness
