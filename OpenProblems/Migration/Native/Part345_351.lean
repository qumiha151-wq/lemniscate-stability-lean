import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P351
def rawL : Nat := angleNat% "packed/p351/l.bin"
def rawR : Nat := angleNat% "packed/p351/r.bin"
def rawQ : Nat := angleNat% "packed/p351/q.bin"
def rawB : Nat := angleNat% "packed/p351/b.bin"
def rawP : Nat := angleNat% "packed/p351/p.bin"
def rawMu : Nat := angleNat% "packed/p351/mu.bin"

def trial := piece 279 22 267 266 3772230856 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨62321626763212528456779545219025215774980196110268353945441976260762936579255320113295214975040193477978773845321436416,19249306848011564890504632231521876221969964711377911762102619307278468971013964824322543631410545989186897250725834779533312,22555601276973680331419065301287504223771497128793853642492001624104746402476465987396485942151333457786275311209487075933797584930406400⟩
theorem actual : trial.Checks (limits.errors 703 279) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P351

namespace P350
def rawL : Nat := angleNat% "packed/p350/l.bin"
def rawR : Nat := angleNat% "packed/p350/r.bin"
def rawQ : Nat := angleNat% "packed/p350/q.bin"
def rawB : Nat := angleNat% "packed/p350/b.bin"
def rawP : Nat := angleNat% "packed/p350/p.bin"
def rawMu : Nat := angleNat% "packed/p350/mu.bin"

def trial := piece 279 22 268 267 3674370636 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨96755958015789575481877683137532891771602437020644372318246752667435780438929373189080493798644297141562204956930934784,29578599320570578074157585872085938141407940131678881722997405753185191349498764949534164517299939783621554546872863096185696,23293038572700393855730412694634247950455538867904267551618697748879213330286619614292136008391673441075222384839569421383611741525985280⟩
theorem actual : trial.Checks (limits.errors 703 279) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P350

namespace P349
def rawL : Nat := angleNat% "packed/p349/l.bin"
def rawR : Nat := angleNat% "packed/p349/r.bin"
def rawQ : Nat := angleNat% "packed/p349/q.bin"
def rawB : Nat := angleNat% "packed/p349/b.bin"
def rawP : Nat := angleNat% "packed/p349/p.bin"
def rawMu : Nat := angleNat% "packed/p349/mu.bin"

def trial := piece 279 22 270 268 3578900245 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨156344317004131850964730051173910657235635316654230964550872338775140575858104296196491712804973048532930133215100177152,48493789856814151064395090283522458273056173757316691504891987872663883622572819154059610624052364398756859667595045763897408,21358387717964436451474122922163648639222861439815976982997531372849152438607564370454283716008080519766985927769527843159861052556841216⟩
theorem actual : trial.Checks (limits.errors 703 279) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P349

namespace P348
def rawL : Nat := angleNat% "packed/p348/l.bin"
def rawR : Nat := angleNat% "packed/p348/r.bin"
def rawQ : Nat := angleNat% "packed/p348/q.bin"
def rawB : Nat := angleNat% "packed/p348/b.bin"
def rawP : Nat := angleNat% "packed/p348/p.bin"
def rawMu : Nat := angleNat% "packed/p348/mu.bin"

def trial := piece 279 24 273 270 3486987630 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨237355067726523262941134759980214780213864780240511866674345763765847732516201653581137366776273190798887082211729927808,74563386742059820904057966900367624385842579493986142352855423682332207986449371034139901421027236433819763157837186612983136,14966914792748652699712382297061681841204312637222571070735741944420269928703166248563676094305031265593443183627900441400271842901412352⟩
theorem actual : trial.Checks (limits.errors 703 279) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P348

namespace P347
def rawL : Nat := angleNat% "packed/p347/l.bin"
def rawR : Nat := angleNat% "packed/p347/r.bin"
def rawQ : Nat := angleNat% "packed/p347/q.bin"
def rawB : Nat := angleNat% "packed/p347/b.bin"
def rawP : Nat := angleNat% "packed/p347/p.bin"
def rawMu : Nat := angleNat% "packed/p347/mu.bin"

def trial := piece 287 24 274 273 3397045570 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨25491573495565706373321508144333818293111159598743447315408584158759160132792522987405779594874654321595339027347215616,8274752720206494555275850260739941206839261194225939337141093762742397781405355010555784082556067087141577122089003898490080,11085644900330625775842888679579625178230300267675302542242900339157770199311505487255826954886814865807847115607502713643374383519435264⟩
theorem actual : trial.Checks (limits.errors 703 287) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P347

namespace P346
def rawL : Nat := angleNat% "packed/p346/l.bin"
def rawR : Nat := angleNat% "packed/p346/r.bin"
def rawQ : Nat := angleNat% "packed/p346/q.bin"
def rawB : Nat := angleNat% "packed/p346/b.bin"
def rawP : Nat := angleNat% "packed/p346/p.bin"
def rawMu : Nat := angleNat% "packed/p346/mu.bin"

def trial := piece 287 24 275 274 3309956517 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨40921655135725742575096404105406691301369212720502270279298443808184155101751728273890738458309605355182662504387549824,13172438322928627865972355951970726709411261136784230181801482212905585566536349005501370047105740966859641374920104819506944,12156477030589314850692851194191513613977830685774739279949459177512454871588966614659562516714987162250613957196397891930502990348230400⟩
theorem actual : trial.Checks (limits.errors 703 287) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P346

namespace P345
def rawL : Nat := angleNat% "packed/p345/l.bin"
def rawR : Nat := angleNat% "packed/p345/r.bin"
def rawQ : Nat := angleNat% "packed/p345/q.bin"
def rawB : Nat := angleNat% "packed/p345/b.bin"
def rawP : Nat := angleNat% "packed/p345/p.bin"
def rawMu : Nat := angleNat% "packed/p345/mu.bin"

def trial := piece 287 24 278 275 3225292710 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨66078772375751517104121848516879003859059612563322481544796074389598242308902948258684927837837826625295138733509649920,21666651122060131139838118452861196077787277646801752789795165098183925248944293596271381210020449196805772097689240699450112,9979996975128413723685966934728394326819261067178035834655278439897463186484795558677788458506861106342007253119957150681151548501661184⟩
theorem actual : trial.Checks (limits.errors 703 287) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P345

end MigrationWitness
