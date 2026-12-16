import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P361
def rawL : Nat := angleNat% "packed/p361/l.bin"
def rawR : Nat := angleNat% "packed/p361/r.bin"
def rawQ : Nat := angleNat% "packed/p361/q.bin"
def rawB : Nat := angleNat% "packed/p361/b.bin"
def rawP : Nat := angleNat% "packed/p361/p.bin"
def rawMu : Nat := angleNat% "packed/p361/mu.bin"

def trial := piece 263 22 250 249 4708331895 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨211040099771301313669103755644862118403911420863040579483199191254035603971509050151486258806272476247453493333279406080,56615492965200456790176844418697297005877339110309913688593914362368377771974450679548681365042395016282297364472156418345984,146022989180928055930198535035371843554473293642714861008490224725299886301474846423553789314713357034590605825037056903652752128455650560⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P361

namespace P360
def rawL : Nat := angleNat% "packed/p360/l.bin"
def rawR : Nat := angleNat% "packed/p360/r.bin"
def rawQ : Nat := angleNat% "packed/p360/q.bin"
def rawB : Nat := angleNat% "packed/p360/b.bin"
def rawP : Nat := angleNat% "packed/p360/p.bin"
def rawMu : Nat := angleNat% "packed/p360/mu.bin"

def trial := piece 263 22 253 250 4683067865 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨334911011424935040257819722672648895213798142110132670263614830650168373170628901243725312370142933696708473757400514304,91590330316297313019516120973727578640881331532378414784928393399023664390538114249685890145363211877094636204247899410131232,114053467596029818800505746074628324816789183445773862407248057424809622250342753479671946293248101114940192858951990896819004974442356480⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P360

end MigrationWitness
