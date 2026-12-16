import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P159
def rawL : Nat := angleNat% "packed/p159/l.bin"
def rawR : Nat := angleNat% "packed/p159/r.bin"
def rawQ : Nat := angleNat% "packed/p159/q.bin"
def rawB : Nat := angleNat% "packed/p159/b.bin"
def rawP : Nat := angleNat% "packed/p159/p.bin"
def rawMu : Nat := angleNat% "packed/p159/mu.bin"

def trial := piece 855 32 836 828 99122258 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨27618556402852336601363411872414941613302991660233068796195853341319737747289525778269458387381685021413632,81392282376637345572847771245302535408236443645726994691389869006187608015549851790542852856826113972138738268928,689640138608733310657328517286036996180535495950468081625803129716882128317073035356739652378445423439826752441261256739840⟩
theorem actual : trial.Checks (limits.errors 703 855) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P159

namespace P158
def rawL : Nat := angleNat% "packed/p158/l.bin"
def rawR : Nat := angleNat% "packed/p158/r.bin"
def rawQ : Nat := angleNat% "packed/p158/q.bin"
def rawB : Nat := angleNat% "packed/p158/b.bin"
def rawP : Nat := angleNat% "packed/p158/p.bin"
def rawMu : Nat := angleNat% "packed/p158/mu.bin"

def trial := piece 855 32 840 836 97393665 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨64138451363168915102325400254193999159345915807705213455900991290808462486527783666167425276159106670469888,188587565079756583321878379506369096165258587035409707868765047139537265335660319480181080990005795012911511785536,585016760470138967470019902662507848673902498466535653867013615430257825534352694724947444520853525817621020898024821847296⟩
theorem actual : trial.Checks (limits.errors 703 855) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P158

namespace P157
def rawL : Nat := angleNat% "packed/p157/l.bin"
def rawR : Nat := angleNat% "packed/p157/r.bin"
def rawQ : Nat := angleNat% "packed/p157/q.bin"
def rawB : Nat := angleNat% "packed/p157/b.bin"
def rawP : Nat := angleNat% "packed/p157/p.bin"
def rawMu : Nat := angleNat% "packed/p157/mu.bin"

def trial := piece 871 32 851 840 95661575 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨13521508990967326441253753983341047262724170613102191614024949583358134992749482701738234287933434204340352,41326306690236445728765144863615441615676621284580703030961492706606249682898202071680018732200734381437899586080,450335570865905320551113487240603622911058703784375002018633697056847814117821049711755084136640690190267309822523584930048⟩
theorem actual : trial.Checks (limits.errors 703 871) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P157

namespace P156
def rawL : Nat := angleNat% "packed/p156/l.bin"
def rawR : Nat := angleNat% "packed/p156/r.bin"
def rawQ : Nat := angleNat% "packed/p156/q.bin"
def rawB : Nat := angleNat% "packed/p156/b.bin"
def rawP : Nat := angleNat% "packed/p156/p.bin"
def rawMu : Nat := angleNat% "packed/p156/mu.bin"

def trial := piece 871 32 855 851 93954815 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨31886549915496657940417999272124578173629939780098879559022764752043069038977147966563404835400978266207488,97381104993313726283749952520336685462606657113136196445273184926715365597563158243574852970340332489484227736512,324886143196540482343471355442960251714386332921617696414917358417897256972146989961948920854554298518348058802535807985920⟩
theorem actual : trial.Checks (limits.errors 703 871) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P156

end MigrationWitness
