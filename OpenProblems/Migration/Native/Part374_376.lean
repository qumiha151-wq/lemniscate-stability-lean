import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P376
def rawL : Nat := angleNat% "packed/p376/l.bin"
def rawR : Nat := angleNat% "packed/p376/r.bin"
def rawQ : Nat := angleNat% "packed/p376/q.bin"
def rawB : Nat := angleNat% "packed/p376/b.bin"
def rawP : Nat := angleNat% "packed/p376/p.bin"
def rawMu : Nat := angleNat% "packed/p376/mu.bin"

def trial := piece 239 22 228 228 5099556268 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3328556094703604885784464419288548593334016341428309727676872609078088320071471766363189136784411853775971821386178842624,778364802166014928212495482360637907227083467568196309386234895648415108773246729499531016909886714354815494712541934890576448,1384581228895876307063429433740734753177163424280112423803185278603964321579977446917470440548060391047998364193904853023332113385399998464⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P376

namespace P375
def rawL : Nat := angleNat% "packed/p375/l.bin"
def rawR : Nat := angleNat% "packed/p375/r.bin"
def rawQ : Nat := angleNat% "packed/p375/q.bin"
def rawB : Nat := angleNat% "packed/p375/b.bin"
def rawP : Nat := angleNat% "packed/p375/p.bin"
def rawMu : Nat := angleNat% "packed/p375/mu.bin"

def trial := piece 239 22 232 228 5085272307 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3918238054146968591794710716062570446992614778974076667121260284181018508530486023459331269748605142783406275927800784256,923912210064685810430311406074092882868367997495568255779796574602126468873987003269948556292632245343183064547854247286534592,1047749753202780086691066631042149809918603826586653772357230467225920633170235998973479600788321067476179227140427822574873984768730073344⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P375

namespace P374
def rawL : Nat := angleNat% "packed/p374/l.bin"
def rawR : Nat := angleNat% "packed/p374/r.bin"
def rawQ : Nat := angleNat% "packed/p374/q.bin"
def rawB : Nat := angleNat% "packed/p374/b.bin"
def rawP : Nat := angleNat% "packed/p374/p.bin"
def rawMu : Nat := angleNat% "packed/p374/mu.bin"

def trial := piece 239 22 232 232 5072959674 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6177646474216147611529120141698405677537594173739628816171983124289090799399634749478378191160059038816076139305702224896,1431560292445719012278933074417615006232542157535652846772817910920060082778577235013254785397246896241251076322000009318290784,691138591130711328015101112058938237333325645637982900653768125049473770866285253297270411927622113473314644002373800022418055474593056768⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P374

end MigrationWitness
