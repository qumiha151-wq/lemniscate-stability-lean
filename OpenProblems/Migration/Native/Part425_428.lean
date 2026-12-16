import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P428
def rawL : Nat := angleNat% "packed/p428/l.bin"
def rawR : Nat := angleNat% "packed/p428/r.bin"
def rawQ : Nat := angleNat% "packed/p428/q.bin"
def rawB : Nat := angleNat% "packed/p428/b.bin"
def rawP : Nat := angleNat% "packed/p428/p.bin"
def rawMu : Nat := angleNat% "packed/p428/mu.bin"

def trial := piece 199 22 191 191 9390564382 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨37806768315598067393715807496477399360470932554419872838209806490018445553050688540797456704531159977169525489285684744911872,5913192593738567800794956537984419555624447729780800797438856174207835745025780239790199175890923434201926704679646868239655289312,6474637345436104796719192339138272768561014366620058759204831166004041713989258240260701771475311477743290970059972975403583559888642273564672⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P428

namespace P427
def rawL : Nat := angleNat% "packed/p427/l.bin"
def rawR : Nat := angleNat% "packed/p427/r.bin"
def rawQ : Nat := angleNat% "packed/p427/q.bin"
def rawB : Nat := angleNat% "packed/p427/b.bin"
def rawP : Nat := angleNat% "packed/p427/p.bin"
def rawMu : Nat := angleNat% "packed/p427/mu.bin"

def trial := piece 199 22 191 191 9350632341 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨43371595450292024829216132774203434780514620012140085033063343388916943011063743851585197912058577675625890792873407863072768,6949299176742905945519987463986921521478563222056639179031946561053450973211070505086194865553181159341800414023846733599800088576,7472716707848038518896567324622276522300290024109961602646636985828981996744441457573272815933961082186601715541580748494924367309720943366144⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P427

namespace P426
def rawL : Nat := angleNat% "packed/p426/l.bin"
def rawR : Nat := angleNat% "packed/p426/r.bin"
def rawQ : Nat := angleNat% "packed/p426/q.bin"
def rawB : Nat := angleNat% "packed/p426/b.bin"
def rawP : Nat := angleNat% "packed/p426/p.bin"
def rawMu : Nat := angleNat% "packed/p426/mu.bin"

def trial := piece 199 22 193 191 9334221032 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨45630343489980656667356609768296419775633655213947784153138781710733694950821476089628363991608522849287658988111112460743168,7767261462513752597096322713830246420418314145825522589825056825320824322527994987963560179482251752378669472045593221588332819680,6644265851600428697740093200681751417985083199658265030921843042711726246806539972523131582781983656361940961289873370053072953685097596698624⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P426

namespace P425
def rawL : Nat := angleNat% "packed/p425/l.bin"
def rawR : Nat := angleNat% "packed/p425/r.bin"
def rawQ : Nat := angleNat% "packed/p425/q.bin"
def rawB : Nat := angleNat% "packed/p425/b.bin"
def rawP : Nat := angleNat% "packed/p425/p.bin"
def rawMu : Nat := angleNat% "packed/p425/mu.bin"

def trial := piece 199 22 194 193 9328773510 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨54780133368624487409788830222576441129075974528683332675698180970695853365329098385471056798813360624956988093609922770832384,8919722413292174186648900646763281723388839181004228453940542148357877236194749208743755668480504734459479580963236090784127993152,3581784846495420617410075725316307369496908710290780740375936225062496712286091597957363772333025491481350382531912447962660095131069212942336⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P425

end MigrationWitness
