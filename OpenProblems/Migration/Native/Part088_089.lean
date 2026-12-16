import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P089
def rawL : Nat := angleNat% "packed/p089/l.bin"
def rawR : Nat := angleNat% "packed/p089/r.bin"
def rawQ : Nat := angleNat% "packed/p089/q.bin"
def rawB : Nat := angleNat% "packed/p089/b.bin"
def rawP : Nat := angleNat% "packed/p089/p.bin"
def rawMu : Nat := angleNat% "packed/p089/mu.bin"

def trial := piece 1663 36 1636 1634 15231266 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4114098441232172078063473137854060019951927725755347981705172745817487226791340948474869861376409858304,44812299259858055522123262363111489368113843025303534831373261131028254773897039113178505554203005930257476064,24609160448357109325702738434812844389765516020971071965314563106900020383501356661594309596405466600056551260786119168⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P089

namespace P088
def rawL : Nat := angleNat% "packed/p088/l.bin"
def rawR : Nat := angleNat% "packed/p088/r.bin"
def rawQ : Nat := angleNat% "packed/p088/q.bin"
def rawB : Nat := angleNat% "packed/p088/b.bin"
def rawP : Nat := angleNat% "packed/p088/p.bin"
def rawMu : Nat := angleNat% "packed/p088/mu.bin"

def trial := piece 1671 36 1645 1636 15232688 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2268064074814897022302052503770720674633827373620019488511199557623505924412648992673937425283986989824,25375750546324296903514676580153139763079918880440197106281305534742422273547049494114299027788206532743125088,18765325906995916077439763685676134772407223240741735444853465343199561668600306555903049125068529415865211549823086592⟩
theorem actual : trial.Checks (limits.errors 703 1671) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P088

end MigrationWitness
