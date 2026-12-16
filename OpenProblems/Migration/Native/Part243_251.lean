import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P251
def rawL : Nat := angleNat% "packed/p251/l.bin"
def rawR : Nat := angleNat% "packed/p251/r.bin"
def rawQ : Nat := angleNat% "packed/p251/q.bin"
def rawB : Nat := angleNat% "packed/p251/b.bin"
def rawP : Nat := angleNat% "packed/p251/p.bin"
def rawMu : Nat := angleNat% "packed/p251/mu.bin"

def trial := piece 503 26 490 488 462346347 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨80047742441873771115410286312263796905358642587850217535749236251577195951522277145328658374339270036408126325632,82896714447734823166249397263797169088781524452540055641701995508461262867771484710439445026228372892645284435968271360,2415963827152550802061332082400269779216303208777860459017455525246255394424123439541192280973524540069592819656722824269360964096⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P251

namespace P250
def rawL : Nat := angleNat% "packed/p250/l.bin"
def rawR : Nat := angleNat% "packed/p250/r.bin"
def rawQ : Nat := angleNat% "packed/p250/q.bin"
def rawB : Nat := angleNat% "packed/p250/b.bin"
def rawP : Nat := angleNat% "packed/p250/p.bin"
def rawMu : Nat := angleNat% "packed/p250/mu.bin"

def trial := piece 503 26 491 490 457022404 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨100387589856313740716951124846302978687721832438508279488087241632267046721744562250573464398265100178157060976768,104711014041328261827251055583530154540890425831194447074151478410473126766275295207512240573821042345453465331806841888,2183506822717700323357983276826284407754445543600729110017473923093705320358013883561129129515270305657471329706200935784887689216⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P250

namespace P249
def rawL : Nat := angleNat% "packed/p249/l.bin"
def rawR : Nat := angleNat% "packed/p249/r.bin"
def rawQ : Nat := angleNat% "packed/p249/q.bin"
def rawB : Nat := angleNat% "packed/p249/b.bin"
def rawP : Nat := angleNat% "packed/p249/p.bin"
def rawMu : Nat := angleNat% "packed/p249/mu.bin"

def trial := piece 503 26 495 491 451561165 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨131647786502673370924896747587061143858023143570465497608549658611274138991806089085775285646163608714301476245632,136740703251597444601008422682171038028831560746465074349360800825029571259316650566101193823880152085354500902612732640,1755239741422239720646456735156276374079160389396987282875854523595682607176843721836054824474947931925277944430717546186876072704⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P249

namespace P248
def rawL : Nat := angleNat% "packed/p248/l.bin"
def rawR : Nat := angleNat% "packed/p248/r.bin"
def rawQ : Nat := angleNat% "packed/p248/q.bin"
def rawB : Nat := angleNat% "packed/p248/b.bin"
def rawP : Nat := angleNat% "packed/p248/p.bin"
def rawMu : Nat := angleNat% "packed/p248/mu.bin"

def trial := piece 503 26 497 495 446113933 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨160554676497290166790425243816332488748395609807583881707658596058677722854289382368909687772774068278199833526400,167938814403153073789888123818926911658904226016812380043408381154083816769683905074899588298524047727134982370208489984,1052907020695310550524547704267238534568626992522016463056903459183759487362516517436890407122194878276496568783116139616490441216⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P248

namespace P247
def rawL : Nat := angleNat% "packed/p247/l.bin"
def rawR : Nat := angleNat% "packed/p247/r.bin"
def rawQ : Nat := angleNat% "packed/p247/q.bin"
def rawB : Nat := angleNat% "packed/p247/b.bin"
def rawP : Nat := angleNat% "packed/p247/p.bin"
def rawMu : Nat := angleNat% "packed/p247/mu.bin"

def trial := piece 503 26 498 497 440483450 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨203655941544385232343859139351116486039982237071108596905639382602099312007466175593011289032793996512296346035840,212339825891075775031398228531694562373065460855074657281496958286541356898353605991875035256372671278866529806810156864,925254944201133056323097326636422954840822574658332817327806808674784310506060279746806293881052392648731919464717138264107415552⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P247

namespace P246
def rawL : Nat := angleNat% "packed/p246/l.bin"
def rawR : Nat := angleNat% "packed/p246/r.bin"
def rawQ : Nat := angleNat% "packed/p246/q.bin"
def rawB : Nat := angleNat% "packed/p246/b.bin"
def rawP : Nat := angleNat% "packed/p246/p.bin"
def rawMu : Nat := angleNat% "packed/p246/mu.bin"

def trial := piece 503 26 497 498 434848110 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨252481082597031510981872949033282043199621984391239754947933303631668235782743891381898436060488938965041524998656,261014731726121766239786085541551343482904383580070646896237289249707458563347249004002022019414733229524013558985257920,1154317778880416666806559033353969961501336782568264510295432564758748171737461847148283821804316832638748373576727140725283116544⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P246

namespace P245
def rawL : Nat := angleNat% "packed/p245/l.bin"
def rawR : Nat := angleNat% "packed/p245/r.bin"
def rawQ : Nat := angleNat% "packed/p245/q.bin"
def rawB : Nat := angleNat% "packed/p245/b.bin"
def rawP : Nat := angleNat% "packed/p245/p.bin"
def rawMu : Nat := angleNat% "packed/p245/mu.bin"

def trial := piece 519 26 504 497 429174320 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10246366140836502214194216424367497530080291852471457089474433175153222700576804590918305396882666671837679259776,11499714767792877645797179009506253883014184165759249255382881720390440715341981437647410824940452852040418394853794432,895887485055432030510762999915644888734621058329292309789364530926537733456712789998563993770010799179071421399928658816957386752⟩
theorem actual : trial.Checks (limits.errors 703 519) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P245

namespace P244
def rawL : Nat := angleNat% "packed/p244/l.bin"
def rawR : Nat := angleNat% "packed/p244/r.bin"
def rawQ : Nat := angleNat% "packed/p244/q.bin"
def rawB : Nat := angleNat% "packed/p244/b.bin"
def rawP : Nat := angleNat% "packed/p244/p.bin"
def rawMu : Nat := angleNat% "packed/p244/mu.bin"

def trial := piece 503 26 503 504 423355138 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨402883375364808218990916504800618576562114432623887679490801525827956621591720346497490178419090888264449904098048,420967767902152733620087539577381103559777545232215498769471040353577792238874721005127978598447411125507656970721154304,529486426514975464333708627041551470596887245027631566159868545174206876009376007261648750136703307251611567737561598544683774976⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P244

namespace P243
def rawL : Nat := angleNat% "packed/p243/l.bin"
def rawR : Nat := angleNat% "packed/p243/r.bin"
def rawQ : Nat := angleNat% "packed/p243/q.bin"
def rawB : Nat := angleNat% "packed/p243/b.bin"
def rawP : Nat := angleNat% "packed/p243/p.bin"
def rawMu : Nat := angleNat% "packed/p243/mu.bin"

def trial := piece 519 26 504 503 417588371 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨16596413519512726575301014369534035778477108828075512390238650901872055002434531308945572865886240480446736240640,18371110952382366037074784489678603338413716075579079670181648097946409858274597042384094161003073512276362771689973984,622553786222942098392158351564217626920128511295110762813249079914418719103223256157970721453299048618286006102412924657086228736⟩
theorem actual : trial.Checks (limits.errors 703 519) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P243

end MigrationWitness
