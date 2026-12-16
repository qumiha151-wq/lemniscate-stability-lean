import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P212
def rawL : Nat := angleNat% "packed/p212/l.bin"
def rawR : Nat := angleNat% "packed/p212/r.bin"
def rawQ : Nat := angleNat% "packed/p212/q.bin"
def rawB : Nat := angleNat% "packed/p212/b.bin"
def rawP : Nat := angleNat% "packed/p212/p.bin"
def rawMu : Nat := angleNat% "packed/p212/mu.bin"

def trial := piece 599 28 589 586 245510365 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨444778808681554325427789367716237440448754978887110901160687943885656313821316371648367630652227749156831635840,649634013422591398896243855050167306766042121465005974504815389967874189157163887761331630796085315335067619084900192,3740372381566756015155838597242224759077137777575646696668971648894564998404626662314257928540490256623314675824296656271542784⟩
theorem actual : trial.Checks (limits.errors 703 599) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P212

namespace P211
def rawL : Nat := angleNat% "packed/p211/l.bin"
def rawR : Nat := angleNat% "packed/p211/r.bin"
def rawQ : Nat := angleNat% "packed/p211/q.bin"
def rawB : Nat := angleNat% "packed/p211/b.bin"
def rawP : Nat := angleNat% "packed/p211/p.bin"
def rawMu : Nat := angleNat% "packed/p211/mu.bin"

def trial := piece 607 28 596 589 241179434 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨171473347104084695996595456413562271910871144553075515098327222772657745453509991772391074566541307638742464256,258242903154525177959296746760250019954382796138577032210278087110229841985499923547295822050400817217184947209867616,2790327694150203549454398696553556924999224499333401231549184368866601608491154431005501380282461171363242387169723768136881664⟩
theorem actual : trial.Checks (limits.errors 703 607) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P211

namespace P210
def rawL : Nat := angleNat% "packed/p210/l.bin"
def rawR : Nat := angleNat% "packed/p210/r.bin"
def rawQ : Nat := angleNat% "packed/p210/q.bin"
def rawB : Nat := angleNat% "packed/p210/b.bin"
def rawP : Nat := angleNat% "packed/p210/p.bin"
def rawMu : Nat := angleNat% "packed/p210/mu.bin"

def trial := piece 615 28 598 596 236982454 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨67714263993798151554695367706327296537325745098230939906935664551118218082848335053760111383111135594549109760,103890362937475566017878877905344693980477188817791370829814118509792812597728933163718613074272075618983202921808480,1959399502144207066051098363525877538737518600784781889008437724486957546890781235727625139504316886071257700626581755668510720⟩
theorem actual : trial.Checks (limits.errors 703 615) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P210

namespace P209
def rawL : Nat := angleNat% "packed/p209/l.bin"
def rawR : Nat := angleNat% "packed/p209/r.bin"
def rawQ : Nat := angleNat% "packed/p209/q.bin"
def rawB : Nat := angleNat% "packed/p209/b.bin"
def rawP : Nat := angleNat% "packed/p209/p.bin"
def rawMu : Nat := angleNat% "packed/p209/mu.bin"

def trial := piece 615 28 602 598 232889635 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨124211451364911139377097697070482673584266266275244667897808112596019070973883779049222998327038894689958373760,190830722875520672722346530969872764336412282051306990294732156168063761925427154482715163552915323717136089336370176,1958225289618597792074678906303322553270640792605206458912296569384909271323310607384684445139886237060677939130093897423795712⟩
theorem actual : trial.Checks (limits.errors 703 615) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P209

namespace P208
def rawL : Nat := angleNat% "packed/p208/l.bin"
def rawR : Nat := angleNat% "packed/p208/r.bin"
def rawQ : Nat := angleNat% "packed/p208/q.bin"
def rawB : Nat := angleNat% "packed/p208/b.bin"
def rawP : Nat := angleNat% "packed/p208/p.bin"
def rawMu : Nat := angleNat% "packed/p208/mu.bin"

def trial := piece 615 28 604 602 228848686 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨225677311416017081014654041633513241315541124102449466762345875540868307532531053255981361320419462325000994048,347473161125271745462790301721216773722956453572949820373397493616553358271459351935716698899973494219398376848015392,2028872524572199610170185932249427642486045165304313812658204912329571117909192144224788015194042989165923464125820973430927872⟩
theorem actual : trial.Checks (limits.errors 703 615) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P208

namespace P207
def rawL : Nat := angleNat% "packed/p207/l.bin"
def rawR : Nat := angleNat% "packed/p207/r.bin"
def rawQ : Nat := angleNat% "packed/p207/q.bin"
def rawB : Nat := angleNat% "packed/p207/b.bin"
def rawP : Nat := angleNat% "packed/p207/p.bin"
def rawMu : Nat := angleNat% "packed/p207/mu.bin"

def trial := piece 623 28 611 604 224966694 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨90452946856922208500151856163362343371933437620210449308081815236132260652226623462285221935021400888651101056,143081439348285926947029840352732302806013263401589736667295919373622892204899138495372900984244411573453621574780512,1703179534315779611825724914068125274542586347196121903526743955669999864514553465183354995261685680228958767254798771233657856⟩
theorem actual : trial.Checks (limits.errors 703 623) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P207

end MigrationWitness
