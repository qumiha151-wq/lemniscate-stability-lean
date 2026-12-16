import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P364
def rawL : Nat := angleNat% "packed/p364/l.bin"
def rawR : Nat := angleNat% "packed/p364/r.bin"
def rawQ : Nat := angleNat% "packed/p364/q.bin"
def rawB : Nat := angleNat% "packed/p364/b.bin"
def rawP : Nat := angleNat% "packed/p364/p.bin"
def rawMu : Nat := angleNat% "packed/p364/mu.bin"

def trial := piece 247 22 247 244 4796155531 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨18302513572532619371732654720880874771243181284943529160501609071453366846793612240894647703710089923048643321010212356224,4645881822675537518693297791669715520220320954523222990622308837925183574636942351190411538675860969046675099505868499104527040,167433440903638265766416912630189540190121598829177048753539432575638699965544037893895942726903882565101607637297372314723116229496544768⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P364

namespace P363
def rawL : Nat := angleNat% "packed/p363/l.bin"
def rawR : Nat := angleNat% "packed/p363/r.bin"
def rawQ : Nat := angleNat% "packed/p363/q.bin"
def rawB : Nat := angleNat% "packed/p363/b.bin"
def rawP : Nat := angleNat% "packed/p363/p.bin"
def rawMu : Nat := angleNat% "packed/p363/mu.bin"

def trial := piece 247 22 248 247 4765370370 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨27029533525204725956250267525596669429145815134938597327305661952135591351562046568614154764303774796084925443775249175552,6905954731755345490568784333124124709703821335848888718832564832487353948019165938990222163347749475262019673390308269150772512,96652016646490798043361099120407375923580928062452348876260651079802546776960980842235217395831929460779915521708523077282064484493136384⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P363

namespace P362
def rawL : Nat := angleNat% "packed/p362/l.bin"
def rawR : Nat := angleNat% "packed/p362/r.bin"
def rawQ : Nat := angleNat% "packed/p362/q.bin"
def rawB : Nat := angleNat% "packed/p362/b.bin"
def rawP : Nat := angleNat% "packed/p362/p.bin"
def rawMu : Nat := angleNat% "packed/p362/mu.bin"

def trial := piece 263 22 249 248 4736032783 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨139402798211644637972591627653171768476747639945299942783844075841156219949288362192707531787501111910012408131458264960,38139770572744306090895343393328170765363460162271485674845083103126953159932103816521561266520513960387763552953974012093184,137789597786121205299237630321594407698703614644555458275346320071766185945917178523340856325206951397724313799192356331691762502211025664⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P362

end MigrationWitness
