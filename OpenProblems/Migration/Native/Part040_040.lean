import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P040
def rawL : Nat := angleNat% "packed/p040/l.bin"
def rawR : Nat := angleNat% "packed/p040/r.bin"
def rawQ : Nat := angleNat% "packed/p040/q.bin"
def rawB : Nat := angleNat% "packed/p040/b.bin"
def rawP : Nat := angleNat% "packed/p040/p.bin"
def rawMu : Nat := angleNat% "packed/p040/mu.bin"

def trial := piece 2191 40 2094 2088 5101327 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨27451133632681961238490881891436449244247401790447797070504003764696712388651315300536950248044544,513265620828091556880046203807751602576437729937099079360145959434398014419772338699177299498844948008224,3547290495706377964632728394362020410149184236982642625846883257717023875332766795335792827602640787389876546120192⟩
theorem actual : trial.Checks (limits.errors 703 2191) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P040

end MigrationWitness
