import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P400
def rawL : Nat := angleNat% "packed/p400/l.bin"
def rawR : Nat := angleNat% "packed/p400/r.bin"
def rawQ : Nat := angleNat% "packed/p400/q.bin"
def rawB : Nat := angleNat% "packed/p400/b.bin"
def rawP : Nat := angleNat% "packed/p400/p.bin"
def rawMu : Nat := angleNat% "packed/p400/mu.bin"

def trial := piece 223 20 216 216 6599388408 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨767618703201325274511340873649817227665953971579903441073324713347410354885548494505820749660865610338196866029243473485824,156244071613283038507020432913079827725529780610137351999001162106755773077202886729990649749746051070774200770058420878786415008,70532049118148243804720293935312432366811714759879478940112603139495028381741684233194962886471850368915350280279273079834324035964185309184⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P400

namespace P399
def rawL : Nat := angleNat% "packed/p399/l.bin"
def rawR : Nat := angleNat% "packed/p399/r.bin"
def rawQ : Nat := angleNat% "packed/p399/q.bin"
def rawB : Nat := angleNat% "packed/p399/b.bin"
def rawP : Nat := angleNat% "packed/p399/p.bin"
def rawMu : Nat := angleNat% "packed/p399/mu.bin"

def trial := piece 223 20 216 216 6522452120 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨862228318178613512807765953189015102466990783304910188164768283011388790393218790022360768979980662183608607750962150483968,174876036852145596160456262812480556058629237923639030682911047611252208251829391918983004991064536554115985208569759697473628384,81916715400620247692913290705734941493169601142412333461008984959111458605879452674245979090277260250774039619491222468616444196975685152768⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P399

namespace P398
def rawL : Nat := angleNat% "packed/p398/l.bin"
def rawR : Nat := angleNat% "packed/p398/r.bin"
def rawQ : Nat := angleNat% "packed/p398/q.bin"
def rawB : Nat := angleNat% "packed/p398/b.bin"
def rawP : Nat := angleNat% "packed/p398/p.bin"
def rawMu : Nat := angleNat% "packed/p398/mu.bin"

def trial := piece 231 20 218 216 6432724027 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨48444563562580290716463300884954048869411428087930932668492807632955237074164806850979091105713648287756973461071567143168,10339104642690128465831602932431585176336160002811506255859385056392766056058929075559503545361028911477370084598286625352237600,68143631007538573385736936474476679456718613584114959605847202047244772041955068134488527656076678973573405369508363708434097057023967208704⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P398

namespace P397
def rawL : Nat := angleNat% "packed/p397/l.bin"
def rawR : Nat := angleNat% "packed/p397/r.bin"
def rawQ : Nat := angleNat% "packed/p397/q.bin"
def rawB : Nat := angleNat% "packed/p397/b.bin"
def rawP : Nat := angleNat% "packed/p397/p.bin"
def rawMu : Nat := angleNat% "packed/p397/mu.bin"

def trial := piece 231 20 219 218 6299126997 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨53786344911230348828453807551279472553708146893459127071052602552538300704927170948919114099255964609729579476180672958208,11519827140483653101255806621383345369519780128359547191453107400335655099330144515441495403162089655746263711727932184556346208,40164263092238203780477426881314851058486065559721288326575632034744133929318846980463173992066969347670819323728460347243879406181904636416⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P397

end MigrationWitness
