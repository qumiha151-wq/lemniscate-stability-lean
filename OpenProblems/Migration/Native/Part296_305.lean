import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P305
def rawL : Nat := angleNat% "packed/p305/l.bin"
def rawR : Nat := angleNat% "packed/p305/r.bin"
def rawQ : Nat := angleNat% "packed/p305/q.bin"
def rawB : Nat := angleNat% "packed/p305/b.bin"
def rawP : Nat := angleNat% "packed/p305/p.bin"
def rawMu : Nat := angleNat% "packed/p305/mu.bin"

def trial := piece 383 24 369 368 1193223509 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨122015347147944099654755704568669800494304353613073393699167047863233735764601606905150641990640902304405468380993408,70616396458088666114635101649005008028714910356280161578594023107085372875018318936431459983101765839066690600528737053280,15895375836769407319654968070642251736820981145542526741377471631374427156499714218344376721499231906793967002756349254514952700466944⟩
theorem actual : trial.Checks (limits.errors 703 383) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P305

namespace P304
def rawL : Nat := angleNat% "packed/p304/l.bin"
def rawR : Nat := angleNat% "packed/p304/r.bin"
def rawQ : Nat := angleNat% "packed/p304/q.bin"
def rawB : Nat := angleNat% "packed/p304/b.bin"
def rawP : Nat := angleNat% "packed/p304/p.bin"
def rawMu : Nat := angleNat% "packed/p304/mu.bin"

def trial := piece 383 24 373 369 1167644663 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨287103356330828689727677670687566381415869812986840818310229466685137107674239730164787001265786903659830924416232704,167956152369228416639263593446334339321157744779572171540946516391216377459668972778921959256804350277578754632953184647584,19617316915827360787766929270816980823641077064888724369466268847567219420389093372870363996299470555132994326639163509051999776568064⟩
theorem actual : trial.Checks (limits.errors 703 383) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P304

namespace P303
def rawL : Nat := angleNat% "packed/p303/l.bin"
def rawR : Nat := angleNat% "packed/p303/r.bin"
def rawQ : Nat := angleNat% "packed/p303/q.bin"
def rawB : Nat := angleNat% "packed/p303/b.bin"
def rawP : Nat := angleNat% "packed/p303/p.bin"
def rawMu : Nat := angleNat% "packed/p303/mu.bin"

def trial := piece 391 24 377 373 1142971651 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨86434647260009727014136344317300271569571690416492822715513795894671793457580789353450937447574380869086151000178432,51905262355079359722805422652319323128248153920394162854483993054450021744779400237408602807501095638918660727562135431520,15401662967582347944704902468736712541910339915039574437500482369261420679359768112044437996736832996658731465076837375352641037676544⟩
theorem actual : trial.Checks (limits.errors 703 391) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P303

namespace P302
def rawL : Nat := angleNat% "packed/p302/l.bin"
def rawR : Nat := angleNat% "packed/p302/r.bin"
def rawQ : Nat := angleNat% "packed/p302/q.bin"
def rawB : Nat := angleNat% "packed/p302/b.bin"
def rawP : Nat := angleNat% "packed/p302/p.bin"
def rawMu : Nat := angleNat% "packed/p302/mu.bin"

def trial := piece 391 24 381 377 1119371466 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨204534965063522858522567157850257241758761618377678908125899649841516618849090351484300681430720326395285837814878720,124227842145494701466405605112047966663737679089638716335236848673370083842881424787077556004665631318064916933028784302496,11626926591968754474452177476425849169734282259813330674412047408783075530762422355658236643395743448602515123158700511785887331740672⟩
theorem actual : trial.Checks (limits.errors 703 391) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P302

namespace P301
def rawL : Nat := angleNat% "packed/p301/l.bin"
def rawR : Nat := angleNat% "packed/p301/r.bin"
def rawQ : Nat := angleNat% "packed/p301/q.bin"
def rawB : Nat := angleNat% "packed/p301/b.bin"
def rawP : Nat := angleNat% "packed/p301/p.bin"
def rawMu : Nat := angleNat% "packed/p301/mu.bin"

def trial := piece 399 24 384 381 1096404259 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨55216697925641576580266649215397233398297506868785856981508303147482603641068985832630158150163691196218108954242432,34457697808789993852240828655213923587609801389216424976980182760528713288723643659956594080312556674003868044735760207456,9901964530805840138524423200657057619903454575581094580220332873816734034461219903465920852546890722175852602178029881761440315732480⟩
theorem actual : trial.Checks (limits.errors 703 399) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P301

namespace P300
def rawL : Nat := angleNat% "packed/p300/l.bin"
def rawR : Nat := angleNat% "packed/p300/r.bin"
def rawQ : Nat := angleNat% "packed/p300/q.bin"
def rawB : Nat := angleNat% "packed/p300/b.bin"
def rawP : Nat := angleNat% "packed/p300/p.bin"
def rawMu : Nat := angleNat% "packed/p300/mu.bin"

def trial := piece 399 24 387 384 1074335140 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨116830443976038273164216675379117133694138930486568294198404161858812539276076013848423209633761671995063747768276992,74016650784380899067855430339331932862346877129284398531066006549344806641685408361115743742874107368115388873868916623648,8768353671866532219414450499736257600220882445377207389884730331877700433916004502986959144475748488267234291708039772159213061064704⟩
theorem actual : trial.Checks (limits.errors 703 399) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P300

namespace P299
def rawL : Nat := angleNat% "packed/p299/l.bin"
def rawR : Nat := angleNat% "packed/p299/r.bin"
def rawQ : Nat := angleNat% "packed/p299/q.bin"
def rawB : Nat := angleNat% "packed/p299/b.bin"
def rawP : Nat := angleNat% "packed/p299/p.bin"
def rawMu : Nat := angleNat% "packed/p299/mu.bin"

def trial := piece 407 24 392 387 1053213719 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨32552446144048635134451048956196396404894508674341542093707089610224984840250570702277683344470153551136584043757184,21182475708307886922290768136183789334715736219866601891596866522577432749086229653091036758053367509705177731699879871616,6577555606723329054536148608994739856777400220859203543823802829463826532156183654235612189475026887381860903412367091671238621684736⟩
theorem actual : trial.Checks (limits.errors 703 407) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P299

namespace P298
def rawL : Nat := angleNat% "packed/p298/l.bin"
def rawR : Nat := angleNat% "packed/p298/r.bin"
def rawQ : Nat := angleNat% "packed/p298/q.bin"
def rawB : Nat := angleNat% "packed/p298/b.bin"
def rawP : Nat := angleNat% "packed/p298/p.bin"
def rawMu : Nat := angleNat% "packed/p298/mu.bin"

def trial := piece 407 24 395 392 1032640392 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨67090102064885036320041976891510953830215895919388430282265031038113196272486723707116617465931833521026874222444032,44082127880383740843443159074998644655781390568136537102077262108525984846038615084790637610923638961052600961740844977728,4784304239962044124559745198640242744930946404702013501684120922506835451250687236902445295255034673944902749893562231238017472456704⟩
theorem actual : trial.Checks (limits.errors 703 407) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P298

namespace P297
def rawL : Nat := angleNat% "packed/p297/l.bin"
def rawR : Nat := angleNat% "packed/p297/r.bin"
def rawQ : Nat := angleNat% "packed/p297/q.bin"
def rawB : Nat := angleNat% "packed/p297/b.bin"
def rawP : Nat := angleNat% "packed/p297/p.bin"
def rawMu : Nat := angleNat% "packed/p297/mu.bin"

def trial := piece 407 24 396 395 1013043806 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨129949538358084362193608694411531893714628117023643967195876820041949631028777284357872037942779925325296093755546496,85592397598893690126961991137132240077779471881546579251199420817482994632481529139449822067596439173594345997010965121216,5653998035617078181640677191015226716262754790707201873358233462103311350183947070113825169098526242559094754280977184596754027159552⟩
theorem actual : trial.Checks (limits.errors 703 407) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P297

namespace P296
def rawL : Nat := angleNat% "packed/p296/l.bin"
def rawR : Nat := angleNat% "packed/p296/r.bin"
def rawQ : Nat := angleNat% "packed/p296/q.bin"
def rawB : Nat := angleNat% "packed/p296/b.bin"
def rawP : Nat := angleNat% "packed/p296/p.bin"
def rawMu : Nat := angleNat% "packed/p296/mu.bin"

def trial := piece 407 24 399 396 988639165 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨231686941706065459636844623082059357538203995766286674634179847378353705523851049221914807964626369858785805882210176,153930469109934323876212393454354066316438824707512918450040726223254098716183890138012121100399976562508536034059363382464,6216257849457059424148803304181293917449734714112421089964510943155146926024321914986091695810979902534115078018098430738753179135232⟩
theorem actual : trial.Checks (limits.errors 703 407) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P296

end MigrationWitness
