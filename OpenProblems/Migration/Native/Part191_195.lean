import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P195
def rawL : Nat := angleNat% "packed/p195/l.bin"
def rawR : Nat := angleNat% "packed/p195/r.bin"
def rawQ : Nat := angleNat% "packed/p195/q.bin"
def rawB : Nat := angleNat% "packed/p195/b.bin"
def rawP : Nat := angleNat% "packed/p195/p.bin"
def rawMu : Nat := angleNat% "packed/p195/mu.bin"

def trial := piece 671 28 660 653 183688550 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨20720973840746892688263910685326710423893456274818317587933363706927332045699121782831409766478775483651401344,38017927653915806519424088400190934026532481227996027389267411004612220973163069022634232250056755659524926705711360,254351097172016337253539291355256448843876966619723189550642696874839343562353669707979259836471816717270457905702377475860480⟩
theorem actual : trial.Checks (limits.errors 703 671) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P195

namespace P194
def rawL : Nat := angleNat% "packed/p194/l.bin"
def rawR : Nat := angleNat% "packed/p194/r.bin"
def rawQ : Nat := angleNat% "packed/p194/q.bin"
def rawB : Nat := angleNat% "packed/p194/b.bin"
def rawP : Nat := angleNat% "packed/p194/p.bin"
def rawMu : Nat := angleNat% "packed/p194/mu.bin"

def trial := piece 679 28 663 660 180614617 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9161063558632359294835967813870857484595316440274737115077234586207163304494590636158960538636154790252326272,17056616631596767031059735771460628285680637700960321346696870502595902346168859679200404290394041604455067314172704,178893283420887199031270248375207807537638525136755383920723461811420634162527745307254703273886404970168087247550457079947520⟩
theorem actual : trial.Checks (limits.errors 703 679) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P194

namespace P193
def rawL : Nat := angleNat% "packed/p193/l.bin"
def rawR : Nat := angleNat% "packed/p193/r.bin"
def rawQ : Nat := angleNat% "packed/p193/q.bin"
def rawB : Nat := angleNat% "packed/p193/b.bin"
def rawP : Nat := angleNat% "packed/p193/p.bin"
def rawMu : Nat := angleNat% "packed/p193/mu.bin"

def trial := piece 679 28 666 663 177629569 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨16292971487137021762827130105850548164072423005671767798099019434646265656343248989875256342258997550916514304,30451910351037194466568356679934160149833288685531272821958762698120930346486715240047482424099259245130878300562784,185553966998389539792256442832072034613628705705295312418218614840290542932575125889566150876201007769616752603601388976879616⟩
theorem actual : trial.Checks (limits.errors 703 679) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P193

namespace P192
def rawL : Nat := angleNat% "packed/p192/l.bin"
def rawR : Nat := angleNat% "packed/p192/r.bin"
def rawQ : Nat := angleNat% "packed/p192/q.bin"
def rawB : Nat := angleNat% "packed/p192/b.bin"
def rawP : Nat := angleNat% "packed/p192/p.bin"
def rawMu : Nat := angleNat% "packed/p192/mu.bin"

def trial := piece 687 28 669 666 174712665 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7321133670595230754554377871816516302897843393568163882839311564192528748816863872884989481324971017373565440,13996569420987697930117998724261537546728361844022908740663520116983904594986931691768912244946645598572054406670944,194948994786702852623882476650937496341404635033452122330691474462709917891316719717118766560976740079550084961304290754150912⟩
theorem actual : trial.Checks (limits.errors 703 687) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P192

namespace P191
def rawL : Nat := angleNat% "packed/p191/l.bin"
def rawR : Nat := angleNat% "packed/p191/r.bin"
def rawQ : Nat := angleNat% "packed/p191/q.bin"
def rawB : Nat := angleNat% "packed/p191/b.bin"
def rawP : Nat := angleNat% "packed/p191/p.bin"
def rawMu : Nat := angleNat% "packed/p191/mu.bin"

def trial := piece 687 28 676 669 171783168 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨13015691929363153261330746853844644195157454160121131141621116243481770756069562526220815774301355647570642432,25007713163840249652106573397522685294951251007643500005721481860316445879644947376844120819331030809169635300032224,153726132826460991753385196058211973025765224489222432561979200968102708575698122214044009730781610068706533103014140066922496⟩
theorem actual : trial.Checks (limits.errors 703 687) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P191

end MigrationWitness
