import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P424
def rawL : Nat := angleNat% "packed/p424/l.bin"
def rawR : Nat := angleNat% "packed/p424/r.bin"
def rawQ : Nat := angleNat% "packed/p424/q.bin"
def rawB : Nat := angleNat% "packed/p424/b.bin"
def rawP : Nat := angleNat% "packed/p424/p.bin"
def rawMu : Nat := angleNat% "packed/p424/mu.bin"

def trial := piece 199 22 193 194 9219164119 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨81614562556671488891425045416041353940145102434309445565628205592019341760657008021678682444071614062465787607103610782049280,12865727137879692093131211589688031655344107473600792243252615448963009761243771733455956089931743370243858168824393583213532370976,3861791680221921952369549839142639503864767722074793358730973061458793013991755463823369137106748210766959563062148237961214101467863908781568⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P424

namespace P423
def rawL : Nat := angleNat% "packed/p423/l.bin"
def rawR : Nat := angleNat% "packed/p423/r.bin"
def rawQ : Nat := angleNat% "packed/p423/q.bin"
def rawB : Nat := angleNat% "packed/p423/b.bin"
def rawP : Nat := angleNat% "packed/p423/p.bin"
def rawMu : Nat := angleNat% "packed/p423/mu.bin"

def trial := piece 207 22 196 193 9089351965 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4674663710377211076264477504559714557062911730197507468640967362804440532237998418565557944084122372284311419676297246793984,807534074756781217871913956981546298389234507875708999307644693780058634602749942150213026158415028380049885584497465752118763712,4285139775486231184797629799611034315282413428304928086899203731290173727200976685357205990563525012593429960133224883103245816910068975547392⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P423

namespace P422
def rawL : Nat := angleNat% "packed/p422/l.bin"
def rawR : Nat := angleNat% "packed/p422/r.bin"
def rawQ : Nat := angleNat% "packed/p422/q.bin"
def rawB : Nat := angleNat% "packed/p422/b.bin"
def rawP : Nat := angleNat% "packed/p422/p.bin"
def rawMu : Nat := angleNat% "packed/p422/mu.bin"

def trial := piece 207 22 196 196 8986658190 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4700018438520489938650526380995483182929345053988550356027806973824285102898342247670967630772109140476477342593956186115072,837029820258705203295146934503411834326606037703236497440201687000713114881195569174952658172007268263388931052512257510730650272,2739137649703246079216726417395655950999028132782083110416573537753514051308263146233203817341755138913856582932276634582858249750438533044224⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P422

namespace P421
def rawL : Nat := angleNat% "packed/p421/l.bin"
def rawR : Nat := angleNat% "packed/p421/r.bin"
def rawQ : Nat := angleNat% "packed/p421/q.bin"
def rawB : Nat := angleNat% "packed/p421/b.bin"
def rawP : Nat := angleNat% "packed/p421/p.bin"
def rawMu : Nat := angleNat% "packed/p421/mu.bin"

def trial := piece 207 22 197 196 8907884190 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6039912978100755514170932080523752378576843090651317626701445660344727299296020491839513119172950699655736254419993827142144,1057267428932154982965453071043528926482516684533336621201656350553851511770921406091924328472352195448866804090928633280763062496,2557521229808169482122165159945214687412262667742183674595142490337992605949126110291056112595469388796423792842512274693740927017112478747136⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P421

end MigrationWitness
