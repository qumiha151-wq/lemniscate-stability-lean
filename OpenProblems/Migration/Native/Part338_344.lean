import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P344
def rawL : Nat := angleNat% "packed/p344/l.bin"
def rawR : Nat := angleNat% "packed/p344/r.bin"
def rawQ : Nat := angleNat% "packed/p344/q.bin"
def rawB : Nat := angleNat% "packed/p344/b.bin"
def rawP : Nat := angleNat% "packed/p344/p.bin"
def rawMu : Nat := angleNat% "packed/p344/mu.bin"

def trial := piece 287 24 280 278 3142565411 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨102637491026813084350592712982052340809917292033162482843464371670065664323223688291217114771812590440805294288572417152,33916443059505063427712611135495309356296490263980053496868005706804014631743764410123928610896547526207766475083815587323552,6519102297337344424968343400415752275982098888202241465009450993537046330859148543450074475513097387167040940658716335126153066142446848⟩
theorem actual : trial.Checks (limits.errors 703 287) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P344

namespace P343
def rawL : Nat := angleNat% "packed/p343/l.bin"
def rawR : Nat := angleNat% "packed/p343/r.bin"
def rawQ : Nat := angleNat% "packed/p343/q.bin"
def rawB : Nat := angleNat% "packed/p343/b.bin"
def rawP : Nat := angleNat% "packed/p343/p.bin"
def rawMu : Nat := angleNat% "packed/p343/mu.bin"

def trial := piece 295 24 281 280 3062465745 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨11699879712902203853196287647768854636413803099565056670689125581464742814243628832880024413695792308519497089348812800,4006311623466721344383392381459878537969875980146320013938155330537466036163603841105898831232465001206537269325051432841408,6034332170917692003012491407613672902682975159445561148600572714354761406672100733460141661635180824067210809136097748090827168747657728⟩
theorem actual : trial.Checks (limits.errors 703 295) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P343

namespace P342
def rawL : Nat := angleNat% "packed/p342/l.bin"
def rawR : Nat := angleNat% "packed/p342/r.bin"
def rawQ : Nat := angleNat% "packed/p342/q.bin"
def rawB : Nat := angleNat% "packed/p342/b.bin"
def rawP : Nat := angleNat% "packed/p342/p.bin"
def rawMu : Nat := angleNat% "packed/p342/mu.bin"

def trial := piece 295 24 282 281 2984105742 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨18787872098816825474953948578902806919909827501102178859900324975891989516583568561937428516633787792472392486368278912,6388325347976169809007586830164918723909470650842502448384292213740218453243601386223677771443316628601831029087088423606592,6922531554423236777167165197171808105164163868467191228860914987229327560981041983452929864412935368745017656723020714557510234267860480⟩
theorem actual : trial.Checks (limits.errors 703 295) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P342

namespace P341
def rawL : Nat := angleNat% "packed/p341/l.bin"
def rawR : Nat := angleNat% "packed/p341/r.bin"
def rawQ : Nat := angleNat% "packed/p341/q.bin"
def rawB : Nat := angleNat% "packed/p341/b.bin"
def rawP : Nat := angleNat% "packed/p341/p.bin"
def rawMu : Nat := angleNat% "packed/p341/mu.bin"

def trial := piece 295 24 286 282 2907762886 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨30953609363555916933209541194731643609988513707214774491168407239148731592654268326955953165525706270269130175393592448,10720167068271002459480105011246325878324919137637267314297015780997932054893956008415374687769643496693899368007584233478880,5387575893220169622208549354258697680496409250745455688597625356689319598419768067944049720712293208330159681652057413543185799920952832⟩
theorem actual : trial.Checks (limits.errors 703 295) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P341

namespace P340
def rawL : Nat := angleNat% "packed/p340/l.bin"
def rawR : Nat := angleNat% "packed/p340/r.bin"
def rawQ : Nat := angleNat% "packed/p340/q.bin"
def rawB : Nat := angleNat% "packed/p340/b.bin"
def rawP : Nat := angleNat% "packed/p340/p.bin"
def rawMu : Nat := angleNat% "packed/p340/mu.bin"

def trial := piece 295 24 287 286 2833755506 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨49976823286847776973946134094417590865751494362406547808762235315078174117894889898270181068718368867599171530132982400,17379424329207221244781188975136321116180838829203094836355130622048899067083832696818565088241701795226660362936135271275968,3390265291307068664474554571458488277121013738052154135630389954614230427378395746473616626870542236285153496283429976673557793800505344⟩
theorem actual : trial.Checks (limits.errors 703 295) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P340

namespace P339
def rawL : Nat := angleNat% "packed/p339/l.bin"
def rawR : Nat := angleNat% "packed/p339/r.bin"
def rawQ : Nat := angleNat% "packed/p339/q.bin"
def rawB : Nat := angleNat% "packed/p339/b.bin"
def rawP : Nat := angleNat% "packed/p339/p.bin"
def rawMu : Nat := angleNat% "packed/p339/mu.bin"

def trial := piece 295 24 288 287 2761247074 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨78555186454571020014125882697032361817930398097403127412841167673441194006588509715571252652425580963922925240728784384,27409583632372234445181956526815324905874271532953703020716611871719512077908440348099968084646021528465101578744243916778432,3629872224322474409653192758480541525912672546473824301504236116969026308214586922527842788993191980864333662850876910599436628492543488⟩
theorem actual : trial.Checks (limits.errors 703 295) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P339

namespace P338
def rawL : Nat := angleNat% "packed/p338/l.bin"
def rawR : Nat := angleNat% "packed/p338/r.bin"
def rawQ : Nat := angleNat% "packed/p338/q.bin"
def rawB : Nat := angleNat% "packed/p338/b.bin"
def rawP : Nat := angleNat% "packed/p338/p.bin"
def rawMu : Nat := angleNat% "packed/p338/mu.bin"

def trial := piece 303 24 290 288 2690615623 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9603382935992783569072329300956569539071873221727188036278465671729666568859171272190762744212211643040230176576544384,3471273599276907660907070011339301070072353835496577975518739988339691025287150573838297324710423249320467968673445556127776,3631947511708938155222756251690182671068926042081179734143226078438887961951983845475478491729732393566843356094364618681689816266510592⟩
theorem actual : trial.Checks (limits.errors 703 303) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P338

end MigrationWitness
