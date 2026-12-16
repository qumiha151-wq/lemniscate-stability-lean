import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P028
def rawL : Nat := angleNat% "packed/p028/l.bin"
def rawR : Nat := angleNat% "packed/p028/r.bin"
def rawQ : Nat := angleNat% "packed/p028/q.bin"
def rawB : Nat := angleNat% "packed/p028/b.bin"
def rawP : Nat := angleNat% "packed/p028/p.bin"
def rawMu : Nat := angleNat% "packed/p028/mu.bin"

def trial := piece 2247 48 2155 2158 3249758 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8817044406685555715030822061954228940181101511736149740849076783360355999638568052561226033787648,181564216369775054527937829964808306240787213997892873902154274989057820353313148683068456996132467976704,354549421536468815091707269439005784245292527717756039606622974050308057585563783807665486492125921902378313782784⟩
theorem actual : trial.Checks (limits.errors 703 2247) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P028

end MigrationWitness
