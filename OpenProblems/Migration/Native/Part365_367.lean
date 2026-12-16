import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P367
def rawL : Nat := angleNat% "packed/p367/l.bin"
def rawR : Nat := angleNat% "packed/p367/r.bin"
def rawQ : Nat := angleNat% "packed/p367/q.bin"
def rawB : Nat := angleNat% "packed/p367/b.bin"
def rawP : Nat := angleNat% "packed/p367/p.bin"
def rawMu : Nat := angleNat% "packed/p367/mu.bin"

def trial := piece 247 22 242 239 4898361022 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5921914512136907673961271406903272249365933021083163879335811666972060136151170613795794044585868398727768941400328102912,1456618906956251478947486138877744759675986541780989867247758492469955580462696010932347667874356052603978371074777798012720160,382500401758157279950888165279680021744809058365589699263162107119805600244413353598100428917102753774874604164460345972177234392900889600⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P367

namespace P366
def rawL : Nat := angleNat% "packed/p366/l.bin"
def rawR : Nat := angleNat% "packed/p366/r.bin"
def rawQ : Nat := angleNat% "packed/p366/q.bin"
def rawB : Nat := angleNat% "packed/p366/b.bin"
def rawP : Nat := angleNat% "packed/p366/p.bin"
def rawMu : Nat := angleNat% "packed/p366/mu.bin"

def trial := piece 247 22 243 242 4863016526 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8344634566004632050548155720064673169887308848605841530369012082214226765844427032679265234906856164205137766900709175680,2081290471809308500031492926736206595342409795895888698903545311401662761301182730302595857708321435201007020860488447552326144,245202562074984269498557192469162937993915165291036856691735577094231236493654737651078540195809770313687797270781299859234123278074465280⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P366

namespace P365
def rawL : Nat := angleNat% "packed/p365/l.bin"
def rawR : Nat := angleNat% "packed/p365/r.bin"
def rawQ : Nat := angleNat% "packed/p365/q.bin"
def rawB : Nat := angleNat% "packed/p365/b.bin"
def rawP : Nat := angleNat% "packed/p365/p.bin"
def rawMu : Nat := angleNat% "packed/p365/mu.bin"

def trial := piece 247 22 244 243 4828753278 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨12121392915341640546789242635442626160158536827517008079829398683771119341566268604593079695657532990415373740309805950848,3010887932804524736597607395534056620363955161058452029714428580931914904757388377019439774840968212173939120507136111097158432,233558001875860696188490932107180781027186679145524387963942410897870285697907099205114487748276161209727696450253978264319635071066598912⟩
theorem actual : trial.Checks (limits.errors 703 247) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P365

end MigrationWitness
