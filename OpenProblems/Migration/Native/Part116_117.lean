import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P117
def rawL : Nat := angleNat% "packed/p117/l.bin"
def rawR : Nat := angleNat% "packed/p117/r.bin"
def rawQ : Nat := angleNat% "packed/p117/q.bin"
def rawB : Nat := angleNat% "packed/p117/b.bin"
def rawP : Nat := angleNat% "packed/p117/p.bin"
def rawMu : Nat := angleNat% "packed/p117/mu.bin"

def trial := piece 1343 38 1315 1301 31333371 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨135664729704368699180996859883218206089931513684532892682356816777156979070082154354461720189924270983296,966788584927508187622233977364334150295263464570731405514595113808546719686674738873315921700302807598003434048,2001911416350062116235066105483250414271945851792738512784559382582767941771095912474788613170666347892265068871492457472⟩
theorem actual : trial.Checks (limits.errors 703 1343) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P117

namespace P116
def rawL : Nat := angleNat% "packed/p116/l.bin"
def rawR : Nat := angleNat% "packed/p116/r.bin"
def rawQ : Nat := angleNat% "packed/p116/q.bin"
def rawB : Nat := angleNat% "packed/p116/b.bin"
def rawP : Nat := angleNat% "packed/p116/p.bin"
def rawMu : Nat := angleNat% "packed/p116/mu.bin"

def trial := piece 1351 38 1328 1315 29461851 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨217361984072004234434083246489310811738442319076725396165695087724615043392607749403197695345844719075584,1574935231565720131195671060439448336722270585858542529809020077289967878341547658495232046642454948147455510240,1861415701133947539945161636455440097596055040584028215185259633386089279168557531919099316199907852700542097732834781184⟩
theorem actual : trial.Checks (limits.errors 703 1351) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P116

end MigrationWitness
