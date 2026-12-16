import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P175
def rawL : Nat := angleNat% "packed/p175/l.bin"
def rawR : Nat := angleNat% "packed/p175/r.bin"
def rawQ : Nat := angleNat% "packed/p175/q.bin"
def rawB : Nat := angleNat% "packed/p175/b.bin"
def rawP : Nat := angleNat% "packed/p175/p.bin"
def rawMu : Nat := angleNat% "packed/p175/mu.bin"

def trial := piece 767 28 745 741 131112095 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨179964631519152291488387800481917110397258356698929737754901925295230797964335583087739815133068447841734144,424664735024790602842266468200197953257242115129118741393320626653882809462015866974273490033555120203572378923168,6862883087711506309506535450992230119704342177751741937316883841129681462563616229041254572413111616884219128488333794149120⟩
theorem actual : trial.Checks (limits.errors 703 767) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P175

namespace P174
def rawL : Nat := angleNat% "packed/p174/l.bin"
def rawR : Nat := angleNat% "packed/p174/r.bin"
def rawQ : Nat := angleNat% "packed/p174/q.bin"
def rawB : Nat := angleNat% "packed/p174/b.bin"
def rawP : Nat := angleNat% "packed/p174/p.bin"
def rawMu : Nat := angleNat% "packed/p174/mu.bin"

def trial := piece 767 28 747 745 128860263 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨377497716396357555160671436493442959928818115076702120661170535397521762588874317376600958451996434451339264,890536664819538243680409927367619484043908946867150745328903832066338658461139208069894286345720476614986868861600,8167405537959892175866093826111708377503912415788193556609955383314503140048066430462508646057840501162511795412243245651200⟩
theorem actual : trial.Checks (limits.errors 703 767) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P174

namespace P173
def rawL : Nat := angleNat% "packed/p173/l.bin"
def rawR : Nat := angleNat% "packed/p173/r.bin"
def rawQ : Nat := angleNat% "packed/p173/q.bin"
def rawB : Nat := angleNat% "packed/p173/b.bin"
def rawP : Nat := angleNat% "packed/p173/p.bin"
def rawMu : Nat := angleNat% "packed/p173/mu.bin"

def trial := piece 767 28 754 747 126645749 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨713107337867935145321580562849209227634537796197386603516197755650131856789520153015611909935820159144418944,1695728552229826892814808531166137099566341402763876147987013374765779911359059667340930315938360748869958111694080,7702372782604683728420664775666186808041307790754006788319138224589230342273884888518993807218583413498270866785667373038592⟩
theorem actual : trial.Checks (limits.errors 703 767) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P173

namespace P172
def rawL : Nat := angleNat% "packed/p172/l.bin"
def rawR : Nat := angleNat% "packed/p172/r.bin"
def rawQ : Nat := angleNat% "packed/p172/q.bin"
def rawB : Nat := angleNat% "packed/p172/b.bin"
def rawP : Nat := angleNat% "packed/p172/p.bin"
def rawMu : Nat := angleNat% "packed/p172/mu.bin"

def trial := piece 783 30 761 754 124495926 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨97433675345631621286707954289824269291262538679730606360327017028282102193484742279161812558639595218249088,238443751380686775826596382590809690812404288360198084567695469842287443902002903421756242877452064460611049246016,5268619826170215514576172122086297488171558906160791348066055688363374482997978343014469258707207552645099927564737862238208⟩
theorem actual : trial.Checks (limits.errors 703 783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P172

end MigrationWitness
