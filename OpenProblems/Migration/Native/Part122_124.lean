import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P124
def rawL : Nat := angleNat% "packed/p124/l.bin"
def rawR : Nat := angleNat% "packed/p124/r.bin"
def rawQ : Nat := angleNat% "packed/p124/q.bin"
def rawB : Nat := angleNat% "packed/p124/b.bin"
def rawP : Nat := angleNat% "packed/p124/p.bin"
def rawMu : Nat := angleNat% "packed/p124/mu.bin"

def trial := piece 1215 38 1180 1161 47305715 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨116672404631087647536346430740381410724551530045125139325208609888555581627700090903237061993117679888128,674048282339359642079128450471632911853034612431796884627289703628995436487114869677702473017632568215502976768,5774314821492063841602134758052706399365248424698601868098745714220926053217022942313924349282048697983953505578711403520⟩
theorem actual : trial.Checks (limits.errors 703 1215) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P124

namespace P123
def rawL : Nat := angleNat% "packed/p123/l.bin"
def rawR : Nat := angleNat% "packed/p123/r.bin"
def rawQ : Nat := angleNat% "packed/p123/q.bin"
def rawB : Nat := angleNat% "packed/p123/b.bin"
def rawP : Nat := angleNat% "packed/p123/p.bin"
def rawMu : Nat := angleNat% "packed/p123/mu.bin"

def trial := piece 1239 38 1206 1180 46080759 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨83360135239937614370338498173680362538971670527816691254517306614962233973746100082947871837905372296448,502057135125251651962329056556703204657219289244186475614336990240428300482376043657286737751007182884664797056,4695063516528590109375573901531680374967124746951068069922535160890242518573255837467895420052710709505086600578496699392⟩
theorem actual : trial.Checks (limits.errors 703 1239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P123

namespace P122
def rawL : Nat := angleNat% "packed/p122/l.bin"
def rawR : Nat := angleNat% "packed/p122/r.bin"
def rawQ : Nat := angleNat% "packed/p122/q.bin"
def rawB : Nat := angleNat% "packed/p122/b.bin"
def rawP : Nat := angleNat% "packed/p122/p.bin"
def rawMu : Nat := angleNat% "packed/p122/mu.bin"

def trial := piece 1255 38 1225 1206 44823640 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨134861757702665345558784362558515954663267564805618175617620058406025815413012997104237585330458227039872,835957046443368744950061005083375540582379234726327356014425615508238190855729202624366822398530839539991753856,3597519868232303275297081207054845187748897937347548918892142676776007750372717590322865721976505757912812886723959146496⟩
theorem actual : trial.Checks (limits.errors 703 1255) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P122

end MigrationWitness
