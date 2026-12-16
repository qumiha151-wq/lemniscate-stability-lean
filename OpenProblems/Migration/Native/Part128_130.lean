import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P130
def rawL : Nat := angleNat% "packed/p130/l.bin"
def rawR : Nat := angleNat% "packed/p130/r.bin"
def rawQ : Nat := angleNat% "packed/p130/q.bin"
def rawB : Nat := angleNat% "packed/p130/b.bin"
def rawP : Nat := angleNat% "packed/p130/p.bin"
def rawMu : Nat := angleNat% "packed/p130/mu.bin"

def trial := piece 1095 36 1069 1048 55021809 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨309574333153764947403337451540592333335632372621156201605895620929641062881163890392348032095103015302400,1461719476784844145818227329124430244921893304862822732916929894646346467162047073375069156394685890850062174432,10434199936818069899532948977444786834948982378709223806504577103638143105980357410954704652614324062865043515784390047744⟩
theorem actual : trial.Checks (limits.errors 703 1095) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P130

namespace P129
def rawL : Nat := angleNat% "packed/p129/l.bin"
def rawR : Nat := angleNat% "packed/p129/r.bin"
def rawQ : Nat := angleNat% "packed/p129/q.bin"
def rawB : Nat := angleNat% "packed/p129/b.bin"
def rawP : Nat := angleNat% "packed/p129/p.bin"
def rawMu : Nat := angleNat% "packed/p129/mu.bin"

def trial := piece 1111 36 1085 1069 53705929 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨344413969187024037651607517948593884122716933849184548364751938168826607290590665863437556698169978415488,1675190063820353676147136138479161429384710847215532692875814521307503584315329917272697270261778328329639470400,7788976197782022325059824428642468720498522764232622467996269275115950545190575613731923033257572155688111448204027553792⟩
theorem actual : trial.Checks (limits.errors 703 1111) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P129

namespace P128
def rawL : Nat := angleNat% "packed/p128/l.bin"
def rawR : Nat := angleNat% "packed/p128/r.bin"
def rawQ : Nat := angleNat% "packed/p128/q.bin"
def rawB : Nat := angleNat% "packed/p128/b.bin"
def rawP : Nat := angleNat% "packed/p128/p.bin"
def rawMu : Nat := angleNat% "packed/p128/mu.bin"

def trial := piece 1127 36 1101 1085 52363092 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨409648606076926844002100288749776388007895300636909949882025241094476716506439348391316696234152072854272,2050618558845339086098836300425873034660103955082133390022746518214454310552984250956090600324317127025033452192,8675133503881342657291316003699783904160129213832869528967635200851741838729864856018396133956035388907435156598228877312⟩
theorem actual : trial.Checks (limits.errors 703 1127) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P128

end MigrationWitness
