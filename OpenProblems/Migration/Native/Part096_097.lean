import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P097
def rawL : Nat := angleNat% "packed/p097/l.bin"
def rawR : Nat := angleNat% "packed/p097/r.bin"
def rawQ : Nat := angleNat% "packed/p097/q.bin"
def rawB : Nat := angleNat% "packed/p097/b.bin"
def rawP : Nat := angleNat% "packed/p097/p.bin"
def rawMu : Nat := angleNat% "packed/p097/mu.bin"

def trial := piece 1575 38 1542 1519 18281942 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6873130339018203988005460825199764495795879057274448561235939667360588023055228180564069443672688057600,66685552557160074001427142308462704168388180411760640137116322002078241668067601368491021834569352546228088768,84333091056073858311483964586530121000884863556874277962158336717383416518616866367583522427258107901297444136707715584⟩
theorem actual : trial.Checks (limits.errors 703 1575) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P097

namespace P096
def rawL : Nat := angleNat% "packed/p096/l.bin"
def rawR : Nat := angleNat% "packed/p096/r.bin"
def rawQ : Nat := angleNat% "packed/p096/q.bin"
def rawB : Nat := angleNat% "packed/p096/b.bin"
def rawP : Nat := angleNat% "packed/p096/p.bin"
def rawMu : Nat := angleNat% "packed/p096/mu.bin"

def trial := piece 1599 38 1569 1542 17452244 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4887251315635233634392721501312797012231896818863735502320220355906707133497758572422728363043624032384,49042936760261316742293454101436930839519477451367277653655506007740831365215418973993613899754149191759765088,64545212906086991713863034276007501592838885144464463849308318455324940856478436454802434987277991052453051625033288704⟩
theorem actual : trial.Checks (limits.errors 703 1599) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P096

end MigrationWitness
