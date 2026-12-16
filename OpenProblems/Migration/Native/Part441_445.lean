import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P445
def rawL : Nat := angleNat% "packed/p445/l.bin"
def rawR : Nat := angleNat% "packed/p445/r.bin"
def rawQ : Nat := angleNat% "packed/p445/q.bin"
def rawB : Nat := angleNat% "packed/p445/b.bin"
def rawP : Nat := angleNat% "packed/p445/p.bin"
def rawMu : Nat := angleNat% "packed/p445/mu.bin"

def trial := piece 127 26 117 113 32759280016 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨713301359027517088940459938042813063672558864721162412906851200906220933879215730290658951570646702025957427244202025760768,18169740468526324886262410939633888890657607605530394726554807897435332148412762488353833113691393393445715935979944504320827872,36148296220222003210513374849607157386219929164734446074386075235870284252404197910858247199532151932979641732581315254172128676559939377197056⟩
theorem actual : trial.Checks (limits.errors 703 127) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P445

namespace P444
def rawL : Nat := angleNat% "packed/p444/l.bin"
def rawR : Nat := angleNat% "packed/p444/r.bin"
def rawQ : Nat := angleNat% "packed/p444/q.bin"
def rawB : Nat := angleNat% "packed/p444/b.bin"
def rawP : Nat := angleNat% "packed/p444/p.bin"
def rawMu : Nat := angleNat% "packed/p444/mu.bin"

def trial := piece 135 28 122 117 39689264386 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨203688287027308894582141924353638413839811850322650302539058659668419622279096624528641761315247915558189979402910449041280,7780043503893785687421597328846424139583580325001796886766422743799750308837956118069371025819742670964122897978104706339671648,21276309100129313427932682909119592103422297245640817992720684731818167513748922205548647564669856154686718850718429980059924878850469809915392⟩
theorem actual : trial.Checks (limits.errors 703 135) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P444

namespace P443
def rawL : Nat := angleNat% "packed/p443/l.bin"
def rawR : Nat := angleNat% "packed/p443/r.bin"
def rawQ : Nat := angleNat% "packed/p443/q.bin"
def rawB : Nat := angleNat% "packed/p443/b.bin"
def rawP : Nat := angleNat% "packed/p443/p.bin"
def rawMu : Nat := angleNat% "packed/p443/mu.bin"

def trial := piece 143 28 129 122 45023456109 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨318089304368245431292555857012496540700760242605058278326827814107336406299778554432009174669322665998001074114213525961088,7287882005135974371976324166657925065310347433520176101684802680938056190118949387203789591902449751884520671071441756206137888,54750265561165897887580918206331402407311550681696905177791214242355663949246810512863401700947159096212110846185766570908210690575730149052672⟩
theorem actual : trial.Checks (limits.errors 703 143) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P443

namespace P442
def rawL : Nat := angleNat% "packed/p442/l.bin"
def rawR : Nat := angleNat% "packed/p442/r.bin"
def rawQ : Nat := angleNat% "packed/p442/q.bin"
def rawB : Nat := angleNat% "packed/p442/b.bin"
def rawP : Nat := angleNat% "packed/p442/p.bin"
def rawMu : Nat := angleNat% "packed/p442/mu.bin"

def trial := piece 151 26 137 129 35690178901 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨686639796563257359753590445838460761624673707881355970681312064469476523496375799852551803698416092249876916505311178980480,40138867056821054948303094897028687191034479120483207057766979520430272977646711581592775836223114055439216385698467671111515840,157955554482184914764944269200811140880332943553547338375779773242897988061749427494049011327072835431352430739995114325934561012895120613118208⟩
theorem actual : trial.Checks (limits.errors 703 151) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P442

namespace P441
def rawL : Nat := angleNat% "packed/p441/l.bin"
def rawR : Nat := angleNat% "packed/p441/r.bin"
def rawQ : Nat := angleNat% "packed/p441/q.bin"
def rawB : Nat := angleNat% "packed/p441/b.bin"
def rawP : Nat := angleNat% "packed/p441/p.bin"
def rawMu : Nat := angleNat% "packed/p441/mu.bin"

def trial := piece 159 26 147 137 26022140362 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2167506854475692928919632711427145411142945143554277738480078763414580552915472893829352783726288013234148246077918930609536,245235402362359098492844926948308939016969801127791814213197268203059540720139565074886322742776954674513226636996583710100079136,255595404046463026483906898812504363391628663410167911394720955830121397764906918482485077201100744288779991806601349672641290747625719081136128⟩
theorem actual : trial.Checks (limits.errors 703 159) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P441

end MigrationWitness
