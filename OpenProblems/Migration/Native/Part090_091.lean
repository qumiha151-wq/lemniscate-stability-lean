import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P091
def rawL : Nat := angleNat% "packed/p091/l.bin"
def rawR : Nat := angleNat% "packed/p091/r.bin"
def rawQ : Nat := angleNat% "packed/p091/q.bin"
def rawB : Nat := angleNat% "packed/p091/b.bin"
def rawP : Nat := angleNat% "packed/p091/p.bin"
def rawMu : Nat := angleNat% "packed/p091/mu.bin"

def trial := piece 1655 36 1630 1625 15416602 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4774144994050626185517957232467213237699378871478550703610533683658741386424301916924100778523783254272,51584822372201817907013612777548022416334150450178285027371086156783020319443324135612926413782255407080195648,23833907368737083787045858387567910361559285164086148983278308784933674773978423010131138732427426725756370441802746368⟩
theorem actual : trial.Checks (limits.errors 703 1655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P091

namespace P090
def rawL : Nat := angleNat% "packed/p090/l.bin"
def rawR : Nat := angleNat% "packed/p090/r.bin"
def rawQ : Nat := angleNat% "packed/p090/q.bin"
def rawB : Nat := angleNat% "packed/p090/b.bin"
def rawP : Nat := angleNat% "packed/p090/p.bin"
def rawMu : Nat := angleNat% "packed/p090/mu.bin"

def trial := piece 1663 36 1634 1630 15290634 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3460307235417915477215689449524509697323479719752168074757809360867626060734597720048323500405725404416,37608682286726672996497966979898657359222277819313711135269860224354472988150723366465353531969163490413470752,24904987940804721958280234995628662392882618849555297374365621644783795877206791591004471573437319700431929547679835648⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P090

end MigrationWitness
