import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P145
def rawL : Nat := angleNat% "packed/p145/l.bin"
def rawR : Nat := angleNat% "packed/p145/r.bin"
def rawQ : Nat := angleNat% "packed/p145/q.bin"
def rawB : Nat := angleNat% "packed/p145/b.bin"
def rawP : Nat := angleNat% "packed/p145/p.bin"
def rawMu : Nat := angleNat% "packed/p145/mu.bin"

def trial := piece 951 32 933 921 77394116 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3896772699624626385675247586620487358023830516289971167526611906723099783464825015308946421172376630014336,14286895541117268188887210603475120200380493119155997258989146826808240082831261454955723229289281265105804488672,80601285243601397938806046465581290347721024243117180153478601458717458605859532635023009876353820868947065447879008989184⟩
theorem actual : trial.Checks (limits.errors 703 951) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P145

namespace P144
def rawL : Nat := angleNat% "packed/p144/l.bin"
def rawR : Nat := angleNat% "packed/p144/r.bin"
def rawQ : Nat := angleNat% "packed/p144/q.bin"
def rawB : Nat := angleNat% "packed/p144/b.bin"
def rawP : Nat := angleNat% "packed/p144/p.bin"
def rawMu : Nat := angleNat% "packed/p144/mu.bin"

def trial := piece 959 34 937 933 76078177 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3368437716473485991050740310261129827842776460877397704284017144594487307495070303517601768728250452982144,12398625893910641537948340013857506778384332416328069773257868187230751513751302067366190734200314908345281057824,54672398688204711988779653529821213590298673812864738925729135933419637655956035382468620982517533742422545324752286918400⟩
theorem actual : trial.Checks (limits.errors 703 959) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P144

namespace P143
def rawL : Nat := angleNat% "packed/p143/l.bin"
def rawR : Nat := angleNat% "packed/p143/r.bin"
def rawQ : Nat := angleNat% "packed/p143/q.bin"
def rawB : Nat := angleNat% "packed/p143/b.bin"
def rawP : Nat := angleNat% "packed/p143/p.bin"
def rawMu : Nat := angleNat% "packed/p143/mu.bin"

def trial := piece 967 34 944 937 74808188 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2737990561288325959943336504820012190398297859704154605972134556760109870997517900648557840317287607744512,10285963143144953945148460598079896955700140714997405860449143890467899029683309380216531414366635173128652504064,57496884157461499369516622461395162480731957308345473657268428837871619046303534414749961281925087157245050964030437045248⟩
theorem actual : trial.Checks (limits.errors 703 967) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P143

namespace P142
def rawL : Nat := angleNat% "packed/p142/l.bin"
def rawR : Nat := angleNat% "packed/p142/r.bin"
def rawQ : Nat := angleNat% "packed/p142/q.bin"
def rawB : Nat := angleNat% "packed/p142/b.bin"
def rawP : Nat := angleNat% "packed/p142/p.bin"
def rawMu : Nat := angleNat% "packed/p142/mu.bin"

def trial := piece 975 34 955 944 73555766 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2232763328003685018994202608179694839993990608957660237336486731362330574958897745888235312901954057847040,8547608699968286053727199414608414739401719910234617771125058817732639056968634591626834332637123909783454503200,45497544892230905480112242243181529409161494131506566290836621769971605893234639295495953401498648948114799573993463887872⟩
theorem actual : trial.Checks (limits.errors 703 975) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P142

end MigrationWitness
