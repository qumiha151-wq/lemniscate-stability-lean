import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P392
def rawL : Nat := angleNat% "packed/p392/l.bin"
def rawR : Nat := angleNat% "packed/p392/r.bin"
def rawQ : Nat := angleNat% "packed/p392/q.bin"
def rawB : Nat := angleNat% "packed/p392/b.bin"
def rawP : Nat := angleNat% "packed/p392/p.bin"
def rawMu : Nat := angleNat% "packed/p392/mu.bin"

def trial := piece 231 20 221 221 5781355614 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨74233910257518732820544823650653803826618600387110812167556568665862201012678615281826095756814057787404703783998766235648,16005120004890824053856293596921359283328825264836687408475722582008258451277958305269348628580681049911617682484336596650696864,20251327154437358279253930944155193355105501922893901567432346955462123756957562179965106156160937112575340024049077430411884097258515334144⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P392

namespace P391
def rawL : Nat := angleNat% "packed/p391/l.bin"
def rawR : Nat := angleNat% "packed/p391/r.bin"
def rawQ : Nat := angleNat% "packed/p391/q.bin"
def rawB : Nat := angleNat% "packed/p391/b.bin"
def rawP : Nat := angleNat% "packed/p391/p.bin"
def rawMu : Nat := angleNat% "packed/p391/mu.bin"

def trial := piece 231 20 223 221 5703414136 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨72958553570443965012562283568630117161599767144414780948818468833847378646480854039970884027904137709904509699551869881600,16043966118904712220330728868774621322589483096066950142669615969306990215717801629818517917198155798350453588668685333052311040,15822351821353299854276641093236766206410536711055549542345219821516695726084873777130399249157583700008742172829292355809728416983000129536⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P391

namespace P390
def rawL : Nat := angleNat% "packed/p390/l.bin"
def rawR : Nat := angleNat% "packed/p390/r.bin"
def rawQ : Nat := angleNat% "packed/p390/q.bin"
def rawB : Nat := angleNat% "packed/p390/b.bin"
def rawP : Nat := angleNat% "packed/p390/p.bin"
def rawMu : Nat := angleNat% "packed/p390/mu.bin"

def trial := piece 231 20 223 223 5632638057 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨75536172270844401922762275844492802428339413592839512176035769572249038885654577295491305327199760435311926862050801545216,16354800257710256729717396905347100766268564890213463457808436593291653179123119495618080686554203195379454027108237366399052864,10050002785731060798174928326822624443076091624537836525633899186987804243296563208600303270708880009605779930937741199877124654457228056576⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P390

namespace P389
def rawL : Nat := angleNat% "packed/p389/l.bin"
def rawR : Nat := angleNat% "packed/p389/r.bin"
def rawQ : Nat := angleNat% "packed/p389/q.bin"
def rawB : Nat := angleNat% "packed/p389/b.bin"
def rawP : Nat := angleNat% "packed/p389/p.bin"
def rawMu : Nat := angleNat% "packed/p389/mu.bin"

def trial := piece 231 20 223 223 5567815644 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨76538712142177736055234392932987131651571689212960064766175480149650548032319287347722342068369552615309854920512657286144,16837420414804013388767988398016688302543931486225430448041266830513747107138027407984115673194937309871403955732999333897387136,9957237028994595050923556910835661418743886697223021331234627539440732077361730178346831538188264368066447977853927781932603621403887634432⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P389

end MigrationWitness
