import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P167
def rawL : Nat := angleNat% "packed/p167/l.bin"
def rawR : Nat := angleNat% "packed/p167/r.bin"
def rawQ : Nat := angleNat% "packed/p167/q.bin"
def rawB : Nat := angleNat% "packed/p167/b.bin"
def rawP : Nat := angleNat% "packed/p167/p.bin"
def rawMu : Nat := angleNat% "packed/p167/mu.bin"

def trial := piece 807 30 788 784 114158608 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨93544715335293814748704947196571070899810186926505015992081372593492810013229088347403377444021707123227136,242867605997333841981662481441045858246706359698432595440156628197450070390883529242138034919628685197485967190080,1718631914296231884155576901402016854472942207868861557855700044336288272631455854302648591741128970861964343471155441569792⟩
theorem actual : trial.Checks (limits.errors 703 807) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P167

namespace P166
def rawL : Nat := angleNat% "packed/p166/l.bin"
def rawR : Nat := angleNat% "packed/p166/r.bin"
def rawQ : Nat := angleNat% "packed/p166/q.bin"
def rawB : Nat := angleNat% "packed/p166/b.bin"
def rawP : Nat := angleNat% "packed/p166/p.bin"
def rawMu : Nat := angleNat% "packed/p166/mu.bin"

def trial := piece 807 30 792 788 112154946 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨178508593482785666566641244264921428670289958613322756647775654187852390023654484109192452629439897800458496,468757731161334767914028875568561660094794490170297587003167448147505066923712814332018407620943726593078301183712,1802771389897513413555078344635336244443727257338648197412908072227548692638813342920281377048616380934043216410700531147264⟩
theorem actual : trial.Checks (limits.errors 703 807) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P166

namespace P165
def rawL : Nat := angleNat% "packed/p165/l.bin"
def rawR : Nat := angleNat% "packed/p165/r.bin"
def rawQ : Nat := angleNat% "packed/p165/q.bin"
def rawB : Nat := angleNat% "packed/p165/b.bin"
def rawP : Nat := angleNat% "packed/p165/p.bin"
def rawMu : Nat := angleNat% "packed/p165/mu.bin"

def trial := piece 815 30 803 792 110197734 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨121557392707075229180339559755916087712155049617045582176424491344494608032733289468275272413372111359533312,326885089778611246731421099747974825241089722861800885853893189740792949538022357294490386841820544254689664875392,1326326894420226314065896334437991088575927912248411160484913550345282262896201631926242714993617214865404589650339532906496⟩
theorem actual : trial.Checks (limits.errors 703 815) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P165

namespace P164
def rawL : Nat := angleNat% "packed/p164/l.bin"
def rawR : Nat := angleNat% "packed/p164/r.bin"
def rawQ : Nat := angleNat% "packed/p164/q.bin"
def rawB : Nat := angleNat% "packed/p164/b.bin"
def rawP : Nat := angleNat% "packed/p164/p.bin"
def rawMu : Nat := angleNat% "packed/p164/mu.bin"

def trial := piece 823 30 806 803 108290435 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨75194609515850321180370579897241400487472892243109274023540268803508895934495390367942129869602339941291008,205328975066004611439238269319368093267642890458574173173329622252991335270829500433496345816447426596535699587392,875075831087326217257279018558618474085037511957436592118895268603374788892112216240995101903477312784077911279842413494016⟩
theorem actual : trial.Checks (limits.errors 703 823) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P164

end MigrationWitness
