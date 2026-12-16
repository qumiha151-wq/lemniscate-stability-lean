import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P370
def rawL : Nat := angleNat% "packed/p370/l.bin"
def rawR : Nat := angleNat% "packed/p370/r.bin"
def rawQ : Nat := angleNat% "packed/p370/q.bin"
def rawB : Nat := angleNat% "packed/p370/b.bin"
def rawP : Nat := angleNat% "packed/p370/p.bin"
def rawMu : Nat := angleNat% "packed/p370/mu.bin"

def trial := piece 247 22 237 237 5010866305 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1779724462746371692229897323853950713008986774334726205425228631434447105047886669119017506413699522361505939300909655040,432870924546857966570239814498272368002665922606169907727548267704081201549869114905319135954211827275115733725817483409489632,401670937888623293515482727612204137650876268932581107833667653954511003184950356016223611261130653230143972222915035629659812831522213888⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P370

namespace P369
def rawL : Nat := angleNat% "packed/p369/l.bin"
def rawR : Nat := angleNat% "packed/p369/r.bin"
def rawQ : Nat := angleNat% "packed/p369/q.bin"
def rawB : Nat := angleNat% "packed/p369/b.bin"
def rawP : Nat := angleNat% "packed/p369/p.bin"
def rawMu : Nat := angleNat% "packed/p369/mu.bin"

def trial := piece 247 22 239 237 4972064736 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2549741086350392489695205092084698166580483426574613500348067187705067608778649486618957050795549413023402058549860691968,619434134812612124725458448512889957167369718510714178447938000355421997767676188528427240869779195936218408371217967899574624,427393319763113954266938025317892580311635560230399406730317747541287231282028150875019913021466925663902408841450490912243984465748410368⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P369

namespace P368
def rawL : Nat := angleNat% "packed/p368/l.bin"
def rawR : Nat := angleNat% "packed/p368/r.bin"
def rawQ : Nat := angleNat% "packed/p368/q.bin"
def rawB : Nat := angleNat% "packed/p368/b.bin"
def rawP : Nat := angleNat% "packed/p368/p.bin"
def rawMu : Nat := angleNat% "packed/p368/mu.bin"

def trial := piece 247 22 239 239 4934528984 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4074984325456588713513541885973346497758479205708238556170136190762171901330232274793843794306650545237407130323693879296,987954061829579108054802445182840918743241333880790870472213696815058310813363064251645515518966024915112177469048949455408256,432640306765457758412202153020427882611425569812078999687119244028601236859705165688605407721321506232614389949750046016337805971806859264⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P368

end MigrationWitness
