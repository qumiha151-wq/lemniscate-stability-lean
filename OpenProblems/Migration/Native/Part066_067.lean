import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P067
def rawL : Nat := angleNat% "packed/p067/l.bin"
def rawR : Nat := angleNat% "packed/p067/r.bin"
def rawQ : Nat := angleNat% "packed/p067/q.bin"
def rawB : Nat := angleNat% "packed/p067/b.bin"
def rawP : Nat := angleNat% "packed/p067/p.bin"
def rawMu : Nat := angleNat% "packed/p067/mu.bin"

def trial := piece 1711 38 1678 1671 10618655 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨63934903637368458138670286704081898806506439183717240711833210607616505807300444766593616342230147072,755598214719780191750704841816574527524795959683956700414889791921365969449905528577812761221574820872539776,305749576516101254392776104659823890021125613679510283862941605650594647149285946079381352769263953314635177937729024⟩
theorem actual : trial.Checks (limits.errors 703 1711) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P067

namespace P066
def rawL : Nat := angleNat% "packed/p066/l.bin"
def rawR : Nat := angleNat% "packed/p066/r.bin"
def rawQ : Nat := angleNat% "packed/p066/q.bin"
def rawB : Nat := angleNat% "packed/p066/b.bin"
def rawP : Nat := angleNat% "packed/p066/p.bin"
def rawMu : Nat := angleNat% "packed/p066/mu.bin"

def trial := piece 1711 38 1685 1678 10323581 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨119046843005657241226237210135811304641728706496096758008612140136919955533689929671036551686520794624,1410805981153089504894114112301837768588859368005298409656914687034379983253852862412043442547062050361837344,312777159661425172576734289353587185086543065473208079022469788734827909377458114612479533051191553855216902112031488⟩
theorem actual : trial.Checks (limits.errors 703 1711) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P066

end MigrationWitness
