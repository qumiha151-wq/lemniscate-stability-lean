import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P087
def rawL : Nat := angleNat% "packed/p087/l.bin"
def rawR : Nat := angleNat% "packed/p087/r.bin"
def rawQ : Nat := angleNat% "packed/p087/q.bin"
def rawB : Nat := angleNat% "packed/p087/b.bin"
def rawP : Nat := angleNat% "packed/p087/p.bin"
def rawMu : Nat := angleNat% "packed/p087/mu.bin"

def trial := piece 1663 36 1644 1645 15290983 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4347626925681075555886051124355020338308422788891227334107557245643111908192158773077253032742362781824,48883923533701941916511411703609941211340304934558789053258376660506705679521401979449568456487339697075331616,11500224841189771424687928847263073693961908411771433388436793513898086399142606275750917832691695961395643847682795264⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P087

namespace P086
def rawL : Nat := angleNat% "packed/p086/l.bin"
def rawR : Nat := angleNat% "packed/p086/r.bin"
def rawQ : Nat := angleNat% "packed/p086/q.bin"
def rawB : Nat := angleNat% "packed/p086/b.bin"
def rawP : Nat := angleNat% "packed/p086/p.bin"
def rawMu : Nat := angleNat% "packed/p086/mu.bin"

def trial := piece 1663 36 1641 1644 15404130 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3943574354793678605508129430710104630427366170163952571963560858196988101111676835049781173310155254656,44442481428463722460162009379683681764977079876360109903409205741034178561012750147119358060764802042040833056,11609565014996997837526339910442509248456714159616733688573535120273501488317034752852981551656148497823866020279332864⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P086

end MigrationWitness
