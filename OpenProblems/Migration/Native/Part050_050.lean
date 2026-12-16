import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P050
def rawL : Nat := angleNat% "packed/p050/l.bin"
def rawR : Nat := angleNat% "packed/p050/r.bin"
def rawQ : Nat := angleNat% "packed/p050/q.bin"
def rawB : Nat := angleNat% "packed/p050/b.bin"
def rawP : Nat := angleNat% "packed/p050/p.bin"
def rawMu : Nat := angleNat% "packed/p050/mu.bin"

def trial := piece 2167 38 2072 2056 6635485 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨109723799668123363324011252071102099288379706352127592714928302767835025724781268483354753610388352,2052401286303660785274777446620787113374489833346288982920545897705660689301802538723264435229326813302816,27863935261302119616810919780473470652794597247736503096001560918092576664095188213996862856643146201387986748777216⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P050

end MigrationWitness
