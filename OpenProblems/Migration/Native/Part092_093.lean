import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P093
def rawL : Nat := angleNat% "packed/p093/l.bin"
def rawR : Nat := angleNat% "packed/p093/r.bin"
def rawQ : Nat := angleNat% "packed/p093/q.bin"
def rawB : Nat := angleNat% "packed/p093/b.bin"
def rawP : Nat := angleNat% "packed/p093/p.bin"
def rawMu : Nat := angleNat% "packed/p093/mu.bin"

def trial := piece 1639 36 1608 1598 15903475 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5412137425364082530246629440946944639227877317087330736380737971909836134735493044496168259383175756288,57175413917912193835011483063144238659995461396373739457770678737749901734396202095642735918146110573555660320,46492810148232134092629288856584855910896531935103039644490266648748727109245179139581582493198770717780099857686441728⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P093

namespace P092
def rawL : Nat := angleNat% "packed/p092/l.bin"
def rawR : Nat := angleNat% "packed/p092/r.bin"
def rawQ : Nat := angleNat% "packed/p092/q.bin"
def rawB : Nat := angleNat% "packed/p092/b.bin"
def rawP : Nat := angleNat% "packed/p092/p.bin"
def rawMu : Nat := angleNat% "packed/p092/mu.bin"

def trial := piece 1655 36 1625 1608 15617300 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2925961021481785729031442829657870844097132185113430932033675010616616192284466307156536518237124000512,31518634674630452259066873924088759783475701706363123779722043325199306006185871464228641654306676952010816448,35992900010029093620041069886225387381018007712362120390683458202975345658001409163691457416244296108441113341483618304⟩
theorem actual : trial.Checks (limits.errors 703 1655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P092

end MigrationWitness
