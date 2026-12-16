import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P056
def rawL : Nat := angleNat% "packed/p056/l.bin"
def rawR : Nat := angleNat% "packed/p056/r.bin"
def rawQ : Nat := angleNat% "packed/p056/q.bin"
def rawB : Nat := angleNat% "packed/p056/b.bin"
def rawP : Nat := angleNat% "packed/p056/p.bin"
def rawMu : Nat := angleNat% "packed/p056/mu.bin"

def trial := piece 2079 38 1981 1960 7831084 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨199101615451849929290368998466366068378834289180083210205845994297253603647896067930026515798465024,3310687920932045421124665643809304718914980086830544285819493068763262244201359100103753255654967122432416,69202335508665358975647667190695204706496892262045467543366713248762583205999568742400190237635973085865686465782784⟩
theorem actual : trial.Checks (limits.errors 703 2079) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P056

end MigrationWitness
