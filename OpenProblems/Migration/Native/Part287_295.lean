import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P295
def rawL : Nat := angleNat% "packed/p295/l.bin"
def rawR : Nat := angleNat% "packed/p295/r.bin"
def rawQ : Nat := angleNat% "packed/p295/q.bin"
def rawB : Nat := angleNat% "packed/p295/b.bin"
def rawP : Nat := angleNat% "packed/p295/p.bin"
def rawMu : Nat := angleNat% "packed/p295/mu.bin"

def trial := piece 415 26 403 399 957185053 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨57484261095808914054483875075996128165136055421431953147615153845909114072187437822676239031264253333674969120912640,39253750264409889060815493164176228374537657402392103703601847874158291053584821180785681767510534217875850531324800649664,4549378876808909131208989868176351844633503447931028588996814575617929650443621723273956130221952139993707432521292956700347271534336⟩
theorem actual : trial.Checks (limits.errors 703 415) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P295

namespace P294
def rawL : Nat := angleNat% "packed/p294/l.bin"
def rawR : Nat := angleNat% "packed/p294/r.bin"
def rawQ : Nat := angleNat% "packed/p294/q.bin"
def rawB : Nat := angleNat% "packed/p294/b.bin"
def rawP : Nat := angleNat% "packed/p294/p.bin"
def rawMu : Nat := angleNat% "packed/p294/mu.bin"

def trial := piece 415 24 406 403 924236220 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨93399130008525478069801156707434633709136328477962140647898664813295606689630223668859051540265858188828073482964096,64662731647498440253266496212881922860545827057653621380214926534336945818919355574052134557973780514059278229577619332320,3078598112183169236323340470187665986737228029992047020212702417979493307919055367299786796890648940104551384699635932927314978371584⟩
theorem actual : trial.Checks (limits.errors 703 415) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P294

namespace P293
def rawL : Nat := angleNat% "packed/p293/l.bin"
def rawR : Nat := angleNat% "packed/p293/r.bin"
def rawQ : Nat := angleNat% "packed/p293/q.bin"
def rawB : Nat := angleNat% "packed/p293/b.bin"
def rawP : Nat := angleNat% "packed/p293/p.bin"
def rawMu : Nat := angleNat% "packed/p293/mu.bin"

def trial := piece 415 24 407 406 892554744 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨145569201185977123154295500913314299336151172226748044990867787921257085378692103311485189239167284289861203657917568,101179630613074125295021095263976702064646632027620747495477229314169309543640884750516173765045846015802131400517938996992,3016137781632411633822211480001700004812987560462967267348339027387472178431085907623136438287146642112783663321685292104553512554496⟩
theorem actual : trial.Checks (limits.errors 703 415) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P293

namespace P292
def rawL : Nat := angleNat% "packed/p292/l.bin"
def rawR : Nat := angleNat% "packed/p292/r.bin"
def rawQ : Nat := angleNat% "packed/p292/q.bin"
def rawB : Nat := angleNat% "packed/p292/b.bin"
def rawP : Nat := angleNat% "packed/p292/p.bin"
def rawMu : Nat := angleNat% "packed/p292/mu.bin"

def trial := piece 423 24 409 407 863383227 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨33066818271861777006680006286841575311696906502782168572105775519741119164137770521418978349505313835223389199592960,23406317383245090319632008482273819117176898020014844823023250879738517925834273837107115570709641455798669128928418288608,3209974127502737456419840828181101342248431978550359911287906227352386915717771770501023664139257741915747094374142297346492164235520⟩
theorem actual : trial.Checks (limits.errors 703 423) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P292

namespace P291
def rawL : Nat := angleNat% "packed/p291/l.bin"
def rawR : Nat := angleNat% "packed/p291/r.bin"
def rawQ : Nat := angleNat% "packed/p291/q.bin"
def rawB : Nat := angleNat% "packed/p291/b.bin"
def rawP : Nat := angleNat% "packed/p291/p.bin"
def rawMu : Nat := angleNat% "packed/p291/mu.bin"

def trial := piece 423 26 413 409 836347199 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨48779936012319604522953602995505687983639909788785439901661936711618713503905980349132984817767264435461543248372992,34985747999880174059725656249258590366141166157455465382270087947942416488077464503126225596416123083690245242318275242240,2265662297726430091975641803919945518042886856189626125021565358440440882046867175230202400657621102237751689404824271673351745478400⟩
theorem actual : trial.Checks (limits.errors 703 423) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P291

namespace P290
def rawL : Nat := angleNat% "packed/p290/l.bin"
def rawR : Nat := angleNat% "packed/p290/r.bin"
def rawQ : Nat := angleNat% "packed/p290/q.bin"
def rawB : Nat := angleNat% "packed/p290/b.bin"
def rawP : Nat := angleNat% "packed/p290/p.bin"
def rawMu : Nat := angleNat% "packed/p290/mu.bin"

def trial := piece 423 24 414 413 811469355 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨69607961786812834382569151607718181734289126678964802728212092628035504689559947748328962309877925906996480941632000,50345553431319003836964091183854669642743255356389576723441178377884437792483447551424381037486329797964235029956468324672,1621133018713554184676040828891145133530625303828330429465700939256642714882044933293946263166520271476905207632506321771881210464512⟩
theorem actual : trial.Checks (limits.errors 703 423) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P290

namespace P289
def rawL : Nat := angleNat% "packed/p289/l.bin"
def rawR : Nat := angleNat% "packed/p289/r.bin"
def rawQ : Nat := angleNat% "packed/p289/q.bin"
def rawB : Nat := angleNat% "packed/p289/b.bin"
def rawP : Nat := angleNat% "packed/p289/p.bin"
def rawMu : Nat := angleNat% "packed/p289/mu.bin"

def trial := piece 431 24 416 414 788562959 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14180631366137032960485515003426619580599943258446998125419609432414505241026069364086233707930218595760860514122752,10444496310265269816833163495498719526923384689765726543129084030434047366334470154681888191645189580044303942826974302400,1650261877077649665211013702995424795039857262429702445011175848976830260931595862454872563542388418155752445531723269331561862445312⟩
theorem actual : trial.Checks (limits.errors 703 431) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P289

namespace P288
def rawL : Nat := angleNat% "packed/p288/l.bin"
def rawR : Nat := angleNat% "packed/p288/r.bin"
def rawQ : Nat := angleNat% "packed/p288/q.bin"
def rawB : Nat := angleNat% "packed/p288/b.bin"
def rawP : Nat := angleNat% "packed/p288/p.bin"
def rawMu : Nat := angleNat% "packed/p288/mu.bin"

def trial := piece 431 24 417 416 767443824 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨20193596816830208928189848483115183743503867338228055172266494756455156282510388332600599685326452150073400263280640,14916057444964380044941880372343214418265885453991060271161517813398435701368665192346887883844733952134547858450162669312,1475832144881672410472920334122530059374011204959429294594574288473978679912960118629639472077708186853956980968022913567713141362688⟩
theorem actual : trial.Checks (limits.errors 703 431) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P288

namespace P287
def rawL : Nat := angleNat% "packed/p287/l.bin"
def rawR : Nat := angleNat% "packed/p287/r.bin"
def rawQ : Nat := angleNat% "packed/p287/q.bin"
def rawB : Nat := angleNat% "packed/p287/b.bin"
def rawP : Nat := angleNat% "packed/p287/p.bin"
def rawMu : Nat := angleNat% "packed/p287/mu.bin"

def trial := piece 431 26 420 417 747753691 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨26209836916359519482322745321879984456195396154041530220622049756403506573452665039801299463720098211744025846169600,19556527295684362921060264285291885523053043222676534403199084964102629726435595549053612061282607876310588528621995133184,1229386104881241600343770202492053870976468195252062704345436482954046571755203688752550184657327412962088250278651137474900130113024⟩
theorem actual : trial.Checks (limits.errors 703 431) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P287

end MigrationWitness
