import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P206
def rawL : Nat := angleNat% "packed/p206/l.bin"
def rawR : Nat := angleNat% "packed/p206/r.bin"
def rawQ : Nat := angleNat% "packed/p206/q.bin"
def rawB : Nat := angleNat% "packed/p206/b.bin"
def rawP : Nat := angleNat% "packed/p206/p.bin"
def rawMu : Nat := angleNat% "packed/p206/mu.bin"

def trial := piece 631 28 614 611 221085117 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨37926287458435678516190802863591014896309469182738854640611998438400667742902480436521882382504154775262889088,61108029472551407690811133727942630166408387288757452249892882744444473803826634380797618068956095066919571141612256,1117818680290446815825437540278818538896835370506540306336121587182773098244575443972752018775922600161143146339042150897595904⟩
theorem actual : trial.Checks (limits.errors 703 631) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P206

namespace P205
def rawL : Nat := angleNat% "packed/p205/l.bin"
def rawR : Nat := angleNat% "packed/p205/r.bin"
def rawQ : Nat := angleNat% "packed/p205/q.bin"
def rawB : Nat := angleNat% "packed/p205/b.bin"
def rawP : Nat := angleNat% "packed/p205/p.bin"
def rawMu : Nat := angleNat% "packed/p205/mu.bin"

def trial := piece 631 28 617 614 217373327 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨69501048543554484642613037127545092189072528868764899447378662524357792958785767638590906227581396287404961920,112032533400086662282851227735029824598105039709440156050640235230158550005332189080945088450218767744820629387778912,1152395050726085727318037254917570251574160530445680248078267068965994469327396665984495197413402957562205221623250690509859072⟩
theorem actual : trial.Checks (limits.errors 703 631) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P205

namespace P204
def rawL : Nat := angleNat% "packed/p204/l.bin"
def rawR : Nat := angleNat% "packed/p204/r.bin"
def rawQ : Nat := angleNat% "packed/p204/q.bin"
def rawB : Nat := angleNat% "packed/p204/b.bin"
def rawP : Nat := angleNat% "packed/p204/p.bin"
def rawMu : Nat := angleNat% "packed/p204/mu.bin"

def trial := piece 631 28 620 617 213668447 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨126824426551780700110477393654054345935780760181447653825203922837260691088460690711289917122804618441114801536,205413207388213915876506537608496370995398341943448159080938678810055690956958993446738879414685255386710771360996608,1157597492482367702397326159468649194112868239697631993744371082495776105272437994027785943002977266126316100444691520262405632⟩
theorem actual : trial.Checks (limits.errors 703 631) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P204

namespace P203
def rawL : Nat := angleNat% "packed/p203/l.bin"
def rawR : Nat := angleNat% "packed/p203/r.bin"
def rawQ : Nat := angleNat% "packed/p203/q.bin"
def rawB : Nat := angleNat% "packed/p203/b.bin"
def rawP : Nat := angleNat% "packed/p203/p.bin"
def rawMu : Nat := angleNat% "packed/p203/mu.bin"

def trial := piece 639 28 627 620 210072529 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨53941218070609172311792632507165099260073665171298387125973068898116082983296171591273557009402867900288953984,89659120924840102104695684027540722897246314090939041361648926538918036831233878392543564194327630897710607520068352,890004357369393567299238555000835666290480981253995566233789898271361288006342746518043057731795859495275658140311758948109312⟩
theorem actual : trial.Checks (limits.errors 703 639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P203

namespace P202
def rawL : Nat := angleNat% "packed/p202/l.bin"
def rawR : Nat := angleNat% "packed/p202/r.bin"
def rawQ : Nat := angleNat% "packed/p202/q.bin"
def rawB : Nat := angleNat% "packed/p202/b.bin"
def rawP : Nat := angleNat% "packed/p202/p.bin"
def rawMu : Nat := angleNat% "packed/p202/mu.bin"

def trial := piece 647 28 630 627 206568054 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨23064316043525322125975805027972207204264182354828318815170275262067149209462329380822144727288366189636587008,39022486056340444135957346783219819154236807079480325204974498165369258264572665041049966587874695282855700860752640,614545194239645147918819090086038785308322463740481201165365503767462546109079325683106338214589614530633731963282238608054784⟩
theorem actual : trial.Checks (limits.errors 703 647) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P202

namespace P201
def rawL : Nat := angleNat% "packed/p201/l.bin"
def rawR : Nat := angleNat% "packed/p201/r.bin"
def rawQ : Nat := angleNat% "packed/p201/q.bin"
def rawB : Nat := angleNat% "packed/p201/b.bin"
def rawP : Nat := angleNat% "packed/p201/p.bin"
def rawMu : Nat := angleNat% "packed/p201/mu.bin"

def trial := piece 647 28 633 630 203075550 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨42124423737332743829043873457372768395395524360804515216891585282559897800658807813769669529172913506246214784,71522634957769914634581968259611573502820909383617788498823938252512846562297462079476174477805454131162741127153216,639603763101351803565642866200286474203563177073831025646982215937567060016193293096977728321143885093496797238031600642339328⟩
theorem actual : trial.Checks (limits.errors 703 647) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P201

end MigrationWitness
