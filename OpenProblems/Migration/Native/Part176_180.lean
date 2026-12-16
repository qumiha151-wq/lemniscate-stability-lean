import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P180
def rawL : Nat := angleNat% "packed/p180/l.bin"
def rawR : Nat := angleNat% "packed/p180/r.bin"
def rawQ : Nat := angleNat% "packed/p180/q.bin"
def rawB : Nat := angleNat% "packed/p180/b.bin"
def rawP : Nat := angleNat% "packed/p180/p.bin"
def rawMu : Nat := angleNat% "packed/p180/mu.bin"

def trial := piece 743 28 723 715 142759422 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨487300527507556686027479834144337559677611815560047855605443508722562244806070350050850965245571106695080064,1097360129997056147459002092703102824116965273088197302857900038282766969073073827568176040124879908847350356242176,23817208298326118898040369879814439158364714195940228081298480248419082192370702047783379051023153328350327188179611673460224⟩
theorem actual : trial.Checks (limits.errors 703 743) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P180

namespace P179
def rawL : Nat := angleNat% "packed/p179/l.bin"
def rawR : Nat := angleNat% "packed/p179/r.bin"
def rawQ : Nat := angleNat% "packed/p179/q.bin"
def rawB : Nat := angleNat% "packed/p179/b.bin"
def rawP : Nat := angleNat% "packed/p179/p.bin"
def rawMu : Nat := angleNat% "packed/p179/mu.bin"

def trial := piece 743 28 727 723 140357481 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨846292540163945716873376811925892652586582695923265444622124987549959737766902866781764519851604629677033216,1901245825087872556955607945920012828251311721424456500549253786632803078724892387298769338195177566339508416593248,13663425460234243658892445916207566913642863118860263837382731474909737381659893459748343939796057284508923421640216529044224⟩
theorem actual : trial.Checks (limits.errors 703 743) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P179

namespace P178
def rawL : Nat := angleNat% "packed/p178/l.bin"
def rawR : Nat := angleNat% "packed/p178/r.bin"
def rawQ : Nat := angleNat% "packed/p178/q.bin"
def rawB : Nat := angleNat% "packed/p178/b.bin"
def rawP : Nat := angleNat% "packed/p178/p.bin"
def rawMu : Nat := angleNat% "packed/p178/mu.bin"

def trial := piece 751 28 729 727 138015811 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨396351439657503631848992393518163272641552094100919463316519559709765812049256209545591009538647940480278144,900368867736736548621994283825633897303828607685187570836558732331127547033512221506650675797196653224257620588448,15060306887871067797725997948496063900106784665683175460157529236742164344445640706630790851300036113547717927688496517740288⟩
theorem actual : trial.Checks (limits.errors 703 751) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P178

namespace P177
def rawL : Nat := angleNat% "packed/p177/l.bin"
def rawR : Nat := angleNat% "packed/p177/r.bin"
def rawQ : Nat := angleNat% "packed/p177/q.bin"
def rawB : Nat := angleNat% "packed/p177/b.bin"
def rawP : Nat := angleNat% "packed/p177/p.bin"
def rawMu : Nat := angleNat% "packed/p177/mu.bin"

def trial := piece 751 28 733 729 135649852 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨731173456657312904892392766954461786673311139041140332811302690673700619030593321009395714139799185173876608,1664526177650774359643766430515747618461043977147362290828882550260092582444424030809187178007726473768825551908064,15814458553519048182572002952792938999726084931342178141813941460548775533387655288634259247631726435970006414247675625222144⟩
theorem actual : trial.Checks (limits.errors 703 751) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P177

namespace P176
def rawL : Nat := angleNat% "packed/p176/l.bin"
def rawR : Nat := angleNat% "packed/p176/r.bin"
def rawQ : Nat := angleNat% "packed/p176/q.bin"
def rawB : Nat := angleNat% "packed/p176/b.bin"
def rawP : Nat := angleNat% "packed/p176/p.bin"
def rawMu : Nat := angleNat% "packed/p176/mu.bin"

def trial := piece 759 28 741 733 133346559 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨341411919131716481201743050637828790765597913209746340238431751148643746493541799310781115210796704034355712,797536528416774402565909362775401019592169238364542897198434074867931100280570127806733498464395509461104823021056,10389764138272086696642816756926621539757197869060712179828859568401045319560013233722062427468867242031006196968954524341248⟩
theorem actual : trial.Checks (limits.errors 703 759) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P176

end MigrationWitness
