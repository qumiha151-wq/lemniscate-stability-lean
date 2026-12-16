import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P163
def rawL : Nat := angleNat% "packed/p163/l.bin"
def rawR : Nat := angleNat% "packed/p163/r.bin"
def rawQ : Nat := angleNat% "packed/p163/q.bin"
def rawB : Nat := angleNat% "packed/p163/b.bin"
def rawP : Nat := angleNat% "packed/p163/p.bin"
def rawMu : Nat := angleNat% "packed/p163/mu.bin"

def trial := piece 831 30 810 806 106421397 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨46798044322864767305572131461372133430503148358041849913198111484514747859236499022640088532297403991520512,129749899601363508299446171111376871045522711514970022073694185630738632356604021121557380610211869140672521638272,1094501636398752744984029864272838408198243923666549159416765331146117134025057373640675284579839528056751686960776071055872⟩
theorem actual : trial.Checks (limits.errors 703 831) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P163

namespace P162
def rawL : Nat := angleNat% "packed/p162/l.bin"
def rawR : Nat := angleNat% "packed/p162/r.bin"
def rawQ : Nat := angleNat% "packed/p162/q.bin"
def rawB : Nat := angleNat% "packed/p162/b.bin"
def rawP : Nat := angleNat% "packed/p162/p.bin"
def rawMu : Nat := angleNat% "packed/p162/mu.bin"

def trial := piece 831 30 813 810 104543252 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨112410671185955069663447181183192060580722468138402356910590974291405474960273991167126892078039361385335936,308879146838446166849187990093731676636221375181218888313377430041223441388358678877628696483249475950679750265792,1272479230420105231927426126870344149377031133822492811072536744464196293945461288034296451929471476917488128684776277002240⟩
theorem actual : trial.Checks (limits.errors 703 831) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P162

namespace P161
def rawL : Nat := angleNat% "packed/p161/l.bin"
def rawR : Nat := angleNat% "packed/p161/r.bin"
def rawQ : Nat := angleNat% "packed/p161/q.bin"
def rawB : Nat := angleNat% "packed/p161/b.bin"
def rawP : Nat := angleNat% "packed/p161/p.bin"
def rawMu : Nat := angleNat% "packed/p161/mu.bin"

def trial := piece 847 32 824 813 102694402 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨18512801974942752620890471468536893259325280187246149254805981527020370702118927769395861202593024410431232,53133826136726595587530799005978707710050958305898225038514252220487041285718144154875808466970959478881408198944,1008111602926482499140541725856446009091649232267847237316082277481048318993220146760238958400923076762594978154356465079296⟩
theorem actual : trial.Checks (limits.errors 703 847) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P161

namespace P160
def rawL : Nat := angleNat% "packed/p160/l.bin"
def rawR : Nat := angleNat% "packed/p160/r.bin"
def rawQ : Nat := angleNat% "packed/p160/q.bin"
def rawB : Nat := angleNat% "packed/p160/b.bin"
def rawP : Nat := angleNat% "packed/p160/p.bin"
def rawMu : Nat := angleNat% "packed/p160/mu.bin"

def trial := piece 847 32 828 824 100887830 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨43808114674996183856347434289806917676969102059885530542123414839229180940733572312428939785984151023420928,126139981696241333265250655498584503499036945730294754257610148474932252879417201377973329801989095933805926782944,696256085383700463315868283872963454396602113903774053874238734272562159690372442059782587542179957033255466634235239355392⟩
theorem actual : trial.Checks (limits.errors 703 847) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P160

end MigrationWitness
