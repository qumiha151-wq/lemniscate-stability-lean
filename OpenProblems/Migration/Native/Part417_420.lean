import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P420
def rawL : Nat := angleNat% "packed/p420/l.bin"
def rawR : Nat := angleNat% "packed/p420/r.bin"
def rawQ : Nat := angleNat% "packed/p420/q.bin"
def rawB : Nat := angleNat% "packed/p420/b.bin"
def rawP : Nat := angleNat% "packed/p420/p.bin"
def rawMu : Nat := angleNat% "packed/p420/mu.bin"

def trial := piece 207 22 198 197 8849843305 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7460591633469460213199208999103019053029309646160632418746605841463619150462980675252093398645115896812946091983644106124928,1271266439883842454584008526511893497869465666151098434469445519696830274708876495530583538791159118924920528335454219150760225504,2501861117999707543159295070861010261379206636645017358296982723775399244786658105832896743586800247286002655560683967912523637410421218869248⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P420

namespace P419
def rawL : Nat := angleNat% "packed/p419/l.bin"
def rawR : Nat := angleNat% "packed/p419/r.bin"
def rawQ : Nat := angleNat% "packed/p419/q.bin"
def rawB : Nat := angleNat% "packed/p419/b.bin"
def rawP : Nat := angleNat% "packed/p419/p.bin"
def rawMu : Nat := angleNat% "packed/p419/mu.bin"

def trial := piece 207 22 199 198 8796572694 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8756414688512820144134060935623910813879328162910647377572652809493564467381512999504177354914978585955772719879907755302912,1526802904569860996770618186614718262066532158281082842522666148646462844068071835672872908353859715795991213807269132742580336224,1961028482594024233201079939475210286723455071711283291944577090145413991852463524975482746556290983772083358138383664959605058322689800299520⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P419

namespace P418
def rawL : Nat := angleNat% "packed/p418/l.bin"
def rawR : Nat := angleNat% "packed/p418/r.bin"
def rawQ : Nat := angleNat% "packed/p418/q.bin"
def rawB : Nat := angleNat% "packed/p418/b.bin"
def rawP : Nat := angleNat% "packed/p418/p.bin"
def rawMu : Nat := angleNat% "packed/p418/mu.bin"

def trial := piece 207 22 199 199 8638572457 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8750431291557641252001941628729953959656549076825339154160574933333955750561231653259980321184454230468330796340554443876352,1541938571930975883793527705744684981068980752810093472114134603840311586150706905101757878984657235263053026239272889190175233568,1360199629788719664320784732991363156768490558579220234860384700150181729805151284673347813155699787672006184772684298149311021124293408833536⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P418

namespace P417
def rawL : Nat := angleNat% "packed/p417/l.bin"
def rawR : Nat := angleNat% "packed/p417/r.bin"
def rawQ : Nat := angleNat% "packed/p417/q.bin"
def rawB : Nat := angleNat% "packed/p417/b.bin"
def rawP : Nat := angleNat% "packed/p417/p.bin"
def rawMu : Nat := angleNat% "packed/p417/mu.bin"

def trial := piece 207 22 200 199 8467502498 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7961844423253721685072324653683521126842993657336792748714239493220042771489543049495014782807989242188177480441514625458176,1417103447456910539963761035323390514625146647534902638389598523005040243290421143603787069816409644590329333915004394765684022208,1214599784981898345316232077436415154234441587373671315215810799141848798647963323955061944526597460182119971546792291041232465304959225907200⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P417

end MigrationWitness
