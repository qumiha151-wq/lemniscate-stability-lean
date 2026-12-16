import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P337
def rawL : Nat := angleNat% "packed/p337/l.bin"
def rawR : Nat := angleNat% "packed/p337/r.bin"
def rawQ : Nat := angleNat% "packed/p337/q.bin"
def rawB : Nat := angleNat% "packed/p337/b.bin"
def rawP : Nat := angleNat% "packed/p337/p.bin"
def rawMu : Nat := angleNat% "packed/p337/mu.bin"

def trial := piece 303 24 293 290 2622095960 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨15494240430596819445871756253525248937057071610901292347486085864568166921332612409089969097583866781640952472996555008,5650455890339258268898803605481595786046849675493855379712579341296235117013676434792452335781008117089108850113576847740256,2709368903030626000805805697251437792196377314676291651119045385826681228575185970689267083010055738487316539109804564621044807149606912⟩
theorem actual : trial.Checks (limits.errors 703 303) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P337

namespace P336
def rawL : Nat := angleNat% "packed/p336/l.bin"
def rawR : Nat := angleNat% "packed/p336/r.bin"
def rawQ : Nat := angleNat% "packed/p336/q.bin"
def rawB : Nat := angleNat% "packed/p336/b.bin"
def rawP : Nat := angleNat% "packed/p336/p.bin"
def rawMu : Nat := angleNat% "packed/p336/mu.bin"

def trial := piece 303 24 295 293 2555200193 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨25994434438885565708788670735595589859509057698297422178426789106685197347325351258069323736731792233191374061211481600,9544579332293636915928621610992147567312170163260118436045173622570594389730076158459207007866847943950749153348913641301440,1865562398860364073900679898951715867014730947352303585459696321856939403146703003261922942741032692564847083199791813343701389613080064⟩
theorem actual : trial.Checks (limits.errors 703 303) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P336

namespace P335
def rawL : Nat := angleNat% "packed/p335/l.bin"
def rawR : Nat := angleNat% "packed/p335/r.bin"
def rawQ : Nat := angleNat% "packed/p335/q.bin"
def rawB : Nat := angleNat% "packed/p335/b.bin"
def rawP : Nat := angleNat% "packed/p335/p.bin"
def rawMu : Nat := angleNat% "packed/p335/mu.bin"

def trial := piece 303 24 296 295 2489759071 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨42859142330452909545475539040041547632771643608188338025573792829881504460430894725620021010754878494535430148965778944,15754678088512835942130392427552719194112188460249604232331694322331131579627983737574923388019837349719093380674073537115584,1843098442014780566571531476400147818123867857978202316360005684737622867997828517394645744839034911577460058781858632781774089532398080⟩
theorem actual : trial.Checks (limits.errors 703 303) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P335

namespace P334
def rawL : Nat := angleNat% "packed/p334/l.bin"
def rawR : Nat := angleNat% "packed/p334/r.bin"
def rawQ : Nat := angleNat% "packed/p334/q.bin"
def rawB : Nat := angleNat% "packed/p334/b.bin"
def rawP : Nat := angleNat% "packed/p334/p.bin"
def rawMu : Nat := angleNat% "packed/p334/mu.bin"

def trial := piece 311 24 297 296 2426276751 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5683490163994900608437616933018355017283857273656439697285083896939148784200453442932829144055309955091943885275365376,2145962035089495264256052609446414411104067584763849046150211811539068969638168663271427256223070912228514846269260968636896,2088005899045726280964146767197565219159951627712496379461664908224969158438370513632505042137183244226831189370202062718081398923596288⟩
theorem actual : trial.Checks (limits.errors 703 311) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P334

namespace P333
def rawL : Nat := angleNat% "packed/p333/l.bin"
def rawR : Nat := angleNat% "packed/p333/r.bin"
def rawQ : Nat := angleNat% "packed/p333/q.bin"
def rawB : Nat := angleNat% "packed/p333/b.bin"
def rawP : Nat := angleNat% "packed/p333/p.bin"
def rawMu : Nat := angleNat% "packed/p333/mu.bin"

def trial := piece 311 24 301 297 2364628026 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8879392768020642714292846579741541377924370795361487233925596123340149434979301222591569687879279684277840104466550016,3423319431197586670288884330501040139459564177502655927852477918011552628636465317328732321923605962957876967781950451686208,1677562676825339563443663516830908411186408171573124825481552450339215656121556871697994444226053065894679708488608725336689118227671040⟩
theorem actual : trial.Checks (limits.errors 703 311) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P333

namespace P332
def rawL : Nat := angleNat% "packed/p332/l.bin"
def rawR : Nat := angleNat% "packed/p332/r.bin"
def rawQ : Nat := angleNat% "packed/p332/q.bin"
def rawB : Nat := angleNat% "packed/p332/b.bin"
def rawP : Nat := angleNat% "packed/p332/p.bin"
def rawMu : Nat := angleNat% "packed/p332/mu.bin"

def trial := piece 311 24 302 301 2304306319 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14285213790113985455608658070035735591382001534448152662205289097530902018386307650790390672714147581205182283753876096,5532288066678740368057106841677281480301718879343130932979674179119230699437271141341238851322695236327549364646088045777728,1180647465983079468138793527035875856197302101792941251065589027796272201593572395923298523689159927140511181048344983927584853682974720⟩
theorem actual : trial.Checks (limits.errors 703 311) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P332

namespace P331
def rawL : Nat := angleNat% "packed/p331/l.bin"
def rawR : Nat := angleNat% "packed/p331/r.bin"
def rawQ : Nat := angleNat% "packed/p331/q.bin"
def rawB : Nat := angleNat% "packed/p331/b.bin"
def rawP : Nat := angleNat% "packed/p331/p.bin"
def rawMu : Nat := angleNat% "packed/p331/mu.bin"

def trial := piece 311 24 304 302 2245538182 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨23298281305174176411458829615871895763426788269426494418494125714448109288975697418319975697379573493283088490764934656,9084640876528142672992716966391418457598534410018421077229305374636934099359116743310000573997760306445340543505934806112192,1200782972128239777281223187841874555269150793968041941106871659286133751421227050645173694955785072505791622775447468309014713319614976⟩
theorem actual : trial.Checks (limits.errors 703 311) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P331

end MigrationWitness
