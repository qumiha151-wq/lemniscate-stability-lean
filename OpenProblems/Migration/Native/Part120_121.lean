import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P121
def rawL : Nat := angleNat% "packed/p121/l.bin"
def rawR : Nat := angleNat% "packed/p121/r.bin"
def rawQ : Nat := angleNat% "packed/p121/q.bin"
def rawB : Nat := angleNat% "packed/p121/b.bin"
def rawP : Nat := angleNat% "packed/p121/p.bin"
def rawMu : Nat := angleNat% "packed/p121/mu.bin"

def trial := piece 1279 38 1245 1225 42226368 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨93349622759079637441779453515137527193895041289745762900092760856890174024413761482148354645536483762816,599312727323408959107881938206731029756246874879541790487139420345771030659771504615915858589224232303711909280,3628280280562406404318156285060660917398811735368634918917737012416983802608332257475223000690058169449333579158598713344⟩
theorem actual : trial.Checks (limits.errors 703 1279) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P121

namespace P120
def rawL : Nat := angleNat% "packed/p120/l.bin"
def rawR : Nat := angleNat% "packed/p120/r.bin"
def rawQ : Nat := angleNat% "packed/p120/q.bin"
def rawB : Nat := angleNat% "packed/p120/b.bin"
def rawP : Nat := angleNat% "packed/p120/p.bin"
def rawMu : Nat := angleNat% "packed/p120/mu.bin"

def trial := piece 1295 38 1263 1245 38893004 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨129902027061466594646093941698543547245530725481892283887086797303540858813613353955290014736066480743040,857090850242019470070315251793142024046703749795138013929202047014867656089656032205039992396899270296623849024,3508002328803013072739950845414183774816856233061738369165720878714290844407331511378124108059741965579032881231672219648⟩
theorem actual : trial.Checks (limits.errors 703 1295) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P120

end MigrationWitness
