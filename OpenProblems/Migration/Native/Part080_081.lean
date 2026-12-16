import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P081
def rawL : Nat := angleNat% "packed/p081/l.bin"
def rawR : Nat := angleNat% "packed/p081/r.bin"
def rawQ : Nat := angleNat% "packed/p081/q.bin"
def rawB : Nat := angleNat% "packed/p081/b.bin"
def rawP : Nat := angleNat% "packed/p081/p.bin"
def rawMu : Nat := angleNat% "packed/p081/mu.bin"

def trial := piece 1647 36 1627 1625 15492617 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1825718052759902047786811413552984289277364879548701490159473791447656064654518077439065817135406688896,20485928824879885056911954684655884199636507438377218372743133966793642692092341735189855615680732174399186720,4590631156085955130874070378057103721819431372735228083387105918231270748224236001337528166234531389552010639090690048⟩
theorem actual : trial.Checks (limits.errors 703 1647) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P081

namespace P080
def rawL : Nat := angleNat% "packed/p080/l.bin"
def rawR : Nat := angleNat% "packed/p080/r.bin"
def rawQ : Nat := angleNat% "packed/p080/q.bin"
def rawB : Nat := angleNat% "packed/p080/b.bin"
def rawP : Nat := angleNat% "packed/p080/p.bin"
def rawMu : Nat := angleNat% "packed/p080/mu.bin"

def trial := piece 1639 38 1620 1627 15380081 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2085554364189719915690074150341666758587883350142548045822018652815984125387577334898079610643254172672,22917337592036016020246717441561500708498264304697964837028402709517257631107722249609098612378662868605190496,2912424606255227731026964238882331606642480588809533394822489527576148726853859135875478904877578470988108964737542144⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P080

end MigrationWitness
