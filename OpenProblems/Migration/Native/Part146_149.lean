import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P149
def rawL : Nat := angleNat% "packed/p149/l.bin"
def rawR : Nat := angleNat% "packed/p149/r.bin"
def rawQ : Nat := angleNat% "packed/p149/q.bin"
def rawB : Nat := angleNat% "packed/p149/b.bin"
def rawP : Nat := angleNat% "packed/p149/p.bin"
def rawMu : Nat := angleNat% "packed/p149/mu.bin"

def trial := piece 919 32 902 890 82942077 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10923515159607602837157751344147810166727570006705923440167706376341210573868958151165138544220089401185152,37174873626952860050828029523619722484437035549227216194046298717307211872230288626756008424550598159223271134368,184188294769142120897128466324224757928911515899989007051408225901990283658543807849174144614961028189987629397029360559360⟩
theorem actual : trial.Checks (limits.errors 703 919) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P149

namespace P148
def rawL : Nat := angleNat% "packed/p148/l.bin"
def rawR : Nat := angleNat% "packed/p148/r.bin"
def rawQ : Nat := angleNat% "packed/p148/q.bin"
def rawB : Nat := angleNat% "packed/p148/b.bin"
def rawP : Nat := angleNat% "packed/p148/p.bin"
def rawMu : Nat := angleNat% "packed/p148/mu.bin"

def trial := piece 927 32 906 902 81497730 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8516902787178542250348278175764320432688835901645009956498782748720286079792402749495224804648471357751296,29368307174863671474346560203428580090027461363792773868886457966214011632582399003825569447573532177541301456544,130999259107878538072072006123251859300156238911375606885440651246952180276766383126859697465880453594824827233373311958016⟩
theorem actual : trial.Checks (limits.errors 703 927) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P148

namespace P147
def rawL : Nat := angleNat% "packed/p147/l.bin"
def rawR : Nat := angleNat% "packed/p147/r.bin"
def rawQ : Nat := angleNat% "packed/p147/q.bin"
def rawB : Nat := angleNat% "packed/p147/b.bin"
def rawP : Nat := angleNat% "packed/p147/p.bin"
def rawMu : Nat := angleNat% "packed/p147/mu.bin"

def trial := piece 935 32 915 906 80093569 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6446772140517774472305415398465421790815727741139611894813849985489580979209645275935642636487885910350976,22640054245392933177619501647020343918737247486564932563890417749581426671834606097401608176591912374237992452480,122642309995098496010451258279108863004150697419516414992517558498550173562414051045233204923201084316382182046105338433280⟩
theorem actual : trial.Checks (limits.errors 703 935) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P147

namespace P146
def rawL : Nat := angleNat% "packed/p146/l.bin"
def rawR : Nat := angleNat% "packed/p146/r.bin"
def rawQ : Nat := angleNat% "packed/p146/q.bin"
def rawB : Nat := angleNat% "packed/p146/b.bin"
def rawP : Nat := angleNat% "packed/p146/p.bin"
def rawMu : Nat := angleNat% "packed/p146/mu.bin"

def trial := piece 943 32 921 915 78729627 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5364570469585828076861959566519865038248789415680247744456501714486493420025538751342958525232014152923264,18952842488988789045092062025489747888801565316469268159170398985324638529607969300322663401064886838425717467840,103041789301832359554085726279602334768731420260672284358267497315593480694806374810799848348347144018972636298424054589696⟩
theorem actual : trial.Checks (limits.errors 703 943) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P146

end MigrationWitness
