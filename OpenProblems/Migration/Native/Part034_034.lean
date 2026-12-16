import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P034
def rawL : Nat := angleNat% "packed/p034/l.bin"
def rawR : Nat := angleNat% "packed/p034/r.bin"
def rawQ : Nat := angleNat% "packed/p034/q.bin"
def rawB : Nat := angleNat% "packed/p034/b.bin"
def rawP : Nat := angleNat% "packed/p034/p.bin"
def rawMu : Nat := angleNat% "packed/p034/mu.bin"

def trial := piece 2239 44 2145 2141 4458904 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨11921079227206691647078717769880756666766149609871571653909769130860346560142611806508925522496512,239444258479062502781249747689726232273328466427724295841539171461320255341749398176877849595205279564224,910100243218003033080221688117944852783636353685454847859092809705897347709520090741236930757159628762254908655616⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P034

end MigrationWitness
