import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P119
def rawL : Nat := angleNat% "packed/p119/l.bin"
def rawR : Nat := angleNat% "packed/p119/r.bin"
def rawQ : Nat := angleNat% "packed/p119/q.bin"
def rawB : Nat := angleNat% "packed/p119/b.bin"
def rawP : Nat := angleNat% "packed/p119/p.bin"
def rawMu : Nat := angleNat% "packed/p119/mu.bin"

def trial := piece 1319 38 1286 1263 36003266 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨67593443184114371071495081686514096483149766330489398676070156048834721154023188874245029475522300932352,462423495417848907176662228908755213634417910938218889694017392817843823304192203025263103736499785018004707840,2713498906480045170681352697381511825528394529669087789923198853962424753467475019045321774507748888924687482882336356864⟩
theorem actual : trial.Checks (limits.errors 703 1319) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P119

namespace P118
def rawL : Nat := angleNat% "packed/p118/l.bin"
def rawR : Nat := angleNat% "packed/p118/r.bin"
def rawQ : Nat := angleNat% "packed/p118/q.bin"
def rawB : Nat := angleNat% "packed/p118/b.bin"
def rawP : Nat := angleNat% "packed/p118/p.bin"
def rawMu : Nat := angleNat% "packed/p118/mu.bin"

def trial := piece 1327 38 1301 1286 33500160 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨153243268168737505791942179269153712227796574401461218166738812020984910835000025391767398467186248080896,1068038192085545223951245311326340502386558567182509925322516467099617877037607111619223136418096133442583312416,1950225357715659035245206219127037372125347133448203084133519337360268963868518888366024944930784741293859561880582881280⟩
theorem actual : trial.Checks (limits.errors 703 1327) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P118

end MigrationWitness
