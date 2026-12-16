import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P373
def rawL : Nat := angleNat% "packed/p373/l.bin"
def rawR : Nat := angleNat% "packed/p373/r.bin"
def rawQ : Nat := angleNat% "packed/p373/q.bin"
def rawB : Nat := angleNat% "packed/p373/b.bin"
def rawP : Nat := angleNat% "packed/p373/p.bin"
def rawMu : Nat := angleNat% "packed/p373/mu.bin"

def trial := piece 239 22 234 232 5063473571 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10276912556086343482634912367355486555115835829106431251141435139419118306108577298184785245110669446435909795280728673792,2364911146126387198958229969870868928914396044235350718489597404735747216173170454421409813576121291300487915257567396009526912,629520611791341780612716811719580486995597930230109378934202794285005290164661492694975805907065336856225531329500299029325717339930765056⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P373

namespace P372
def rawL : Nat := angleNat% "packed/p372/l.bin"
def rawR : Nat := angleNat% "packed/p372/r.bin"
def rawQ : Nat := angleNat% "packed/p372/q.bin"
def rawB : Nat := angleNat% "packed/p372/b.bin"
def rawP : Nat := angleNat% "packed/p372/p.bin"
def rawMu : Nat := angleNat% "packed/p372/mu.bin"

def trial := piece 247 22 234 234 5056852722 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨815797996767065212653661148238999741017977132661753922614635261592928309062624583465219532335038150100300662542204087296,191650515230239514961490329405553463763885769704735107617976928963631236472004374485029370772529010887121992097356593394290944,553420997260052074902206047003730342860010950229244673076618692927827418521623183384793720680953592377025062811343684133331405652764904448⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P372

namespace P371
def rawL : Nat := angleNat% "packed/p371/l.bin"
def rawR : Nat := angleNat% "packed/p371/r.bin"
def rawQ : Nat := angleNat% "packed/p371/q.bin"
def rawB : Nat := angleNat% "packed/p371/b.bin"
def rawP : Nat := angleNat% "packed/p371/p.bin"
def rawMu : Nat := angleNat% "packed/p371/mu.bin"

def trial := piece 247 22 237 234 5046848430 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1194061107066879879720110976650060647343519556269350903618346458430340964309077824337215452615166590216979025530667700864,289036638083206046467801162150460764232494120221531555002876627685856156444591146024134889206347050727590968441933081539428640,514018685689939295796541007823253251737595574852445351667014170576608629274781431347853123948008949501673800518639693542009401569695562240⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P371

end MigrationWitness
