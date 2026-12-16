import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P190
def rawL : Nat := angleNat% "packed/p190/l.bin"
def rawR : Nat := angleNat% "packed/p190/r.bin"
def rawQ : Nat := angleNat% "packed/p190/q.bin"
def rawB : Nat := angleNat% "packed/p190/b.bin"
def rawP : Nat := angleNat% "packed/p190/p.bin"
def rawMu : Nat := angleNat% "packed/p190/mu.bin"

def trial := piece 695 28 679 676 168965696 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5763766249477080656278368533645305936644495542267416005544051608820159705079958859756116219725861890957520512,11291139656966330304826346073988274818676681819320592075997948952415998044126947979918268895765303904275914147474144,105887928135370931158542170761240099035452377869803474235635345423299771263868163816720536200455302648806344055637473183252480⟩
theorem actual : trial.Checks (limits.errors 703 695) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P190

namespace P189
def rawL : Nat := angleNat% "packed/p189/l.bin"
def rawR : Nat := angleNat% "packed/p189/r.bin"
def rawQ : Nat := angleNat% "packed/p189/q.bin"
def rawB : Nat := angleNat% "packed/p189/b.bin"
def rawP : Nat := angleNat% "packed/p189/p.bin"
def rawMu : Nat := angleNat% "packed/p189/mu.bin"

def trial := piece 695 28 682 679 166152430 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10163972182193095020539261669136738805186685164757723312603645526627742757656517393599271352191941072656836864,19926170505294744569426656675003716802171272897466321196668937033687330428195237640394677615870867590136912251285280,109449148841445035593516942031251099948880710062944146365768298655255306756580147155772487133290616317152261786194605520345088⟩
theorem actual : trial.Checks (limits.errors 703 695) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P189

namespace P188
def rawL : Nat := angleNat% "packed/p188/l.bin"
def rawR : Nat := angleNat% "packed/p188/r.bin"
def rawQ : Nat := angleNat% "packed/p188/q.bin"
def rawB : Nat := angleNat% "packed/p188/b.bin"
def rawP : Nat := angleNat% "packed/p188/p.bin"
def rawMu : Nat := angleNat% "packed/p188/mu.bin"

def trial := piece 703 28 689 682 163374951 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4531154229408391500067001333860396808500397729185336662207847845746020876412534770833774039708572273301498368,9105549458982342578831625783220381492697343697514542227380787447085130955613406769475927286831014502302671442797632,86759982633011982715215798776129760616665307534551935459665819072462261017842121432977107860864685854512900078947170622703616⟩
theorem actual : trial.Checks (limits.errors 703 703) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P188

namespace P187
def rawL : Nat := angleNat% "packed/p187/l.bin"
def rawR : Nat := angleNat% "packed/p187/r.bin"
def rawQ : Nat := angleNat% "packed/p187/q.bin"
def rawB : Nat := angleNat% "packed/p187/b.bin"
def rawP : Nat := angleNat% "packed/p187/p.bin"
def rawMu : Nat := angleNat% "packed/p187/mu.bin"

def trial := piece 711 28 693 689 160695669 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2049816664708701765355257190764987617850105279271155482108081970146413140144369269217588950191290252880889984,4191297694351290109470894560988382045364268370344397320101008904138915684962224694759222917296577570308780450275872,54746670978837970123257241809470686098269827300078271087324099029963223998836451414662653809327670174741469203740781446198528⟩
theorem actual : trial.Checks (limits.errors 703 711) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P187

namespace P186
def rawL : Nat := angleNat% "packed/p186/l.bin"
def rawR : Nat := angleNat% "packed/p186/r.bin"
def rawQ : Nat := angleNat% "packed/p186/q.bin"
def rawB : Nat := angleNat% "packed/p186/b.bin"
def rawP : Nat := angleNat% "packed/p186/p.bin"
def rawMu : Nat := angleNat% "packed/p186/mu.bin"

def trial := piece 711 28 695 693 157989900 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3612647326844665106224294581744707459239106107906773355524164400586531271089249153652832170661719635060589056,7407067523026583724988576273885368066223279205324423136503606354535292245460888534504493119342746299811477972534624,56354131433701840380225174719951791117064510458917033141825486129816356992072097995833308870463414106913850027275528566958080⟩
theorem actual : trial.Checks (limits.errors 703 711) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P186

end MigrationWitness
