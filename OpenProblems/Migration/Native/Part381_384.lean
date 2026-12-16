import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P384
def rawL : Nat := angleNat% "packed/p384/l.bin"
def rawR : Nat := angleNat% "packed/p384/r.bin"
def rawQ : Nat := angleNat% "packed/p384/q.bin"
def rawB : Nat := angleNat% "packed/p384/b.bin"
def rawP : Nat := angleNat% "packed/p384/p.bin"
def rawMu : Nat := angleNat% "packed/p384/mu.bin"

def trial := piece 231 20 225 225 5316183807 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨65670222270382292365164496907541965090394918628816830231402204413430291418659535519836372688709967092639156191220883780608,14624113410398317598237728270185866677345519002243430765267749981673064554071025994525798390070570453773084629778692198330529472,4150680943389894804955902655362497911822958292267916395826209273319242133986517495923720263456374581954506008120868272230371517396112576512⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P384

namespace P383
def rawL : Nat := angleNat% "packed/p383/l.bin"
def rawR : Nat := angleNat% "packed/p383/r.bin"
def rawQ : Nat := angleNat% "packed/p383/q.bin"
def rawB : Nat := angleNat% "packed/p383/b.bin"
def rawP : Nat := angleNat% "packed/p383/p.bin"
def rawMu : Nat := angleNat% "packed/p383/mu.bin"

def trial := piece 239 20 226 225 5278421452 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3469086630332971163468120171568362325154518635501534079013060746425895257220136965277134733854936908170582971555482120704,803898908981410732201895998796573784566325283942223580090618189658663911175314017370648426184375342773450949099439473888916480,3657734942833989511684059098001736424128059367176230682955152071806883190920698874230654626242231799843534866443896332725355705701117667328⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P383

namespace P382
def rawL : Nat := angleNat% "packed/p382/l.bin"
def rawR : Nat := angleNat% "packed/p382/r.bin"
def rawQ : Nat := angleNat% "packed/p382/q.bin"
def rawB : Nat := angleNat% "packed/p382/b.bin"
def rawP : Nat := angleNat% "packed/p382/p.bin"
def rawMu : Nat := angleNat% "packed/p382/mu.bin"

def trial := piece 239 20 226 226 5243929093 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3267653929153479562365467041726757416604530683733362174903791065074702269463961164815106820629331611102611273144094041088,756309108952668157828285831466136075648591597094081182982253418667808914319066278152693672813960144419837769297221737344425888,3045025225140708165405179482626512319544966080799798929597663096903582040506157629093946870666631298900989276070385054611611121841560873472⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P382

namespace P381
def rawL : Nat := angleNat% "packed/p381/l.bin"
def rawR : Nat := angleNat% "packed/p381/r.bin"
def rawQ : Nat := angleNat% "packed/p381/q.bin"
def rawB : Nat := angleNat% "packed/p381/b.bin"
def rawP : Nat := angleNat% "packed/p381/p.bin"
def rawMu : Nat := angleNat% "packed/p381/mu.bin"

def trial := piece 239 20 226 226 5212304827 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3208369638282158823676784188041345246242336694326234812660487942101912743549205717248611007057697790363691444822068808704,735922521101612600173092248292402665561514828397452549929340765210495267541310199216821482333531148244683994446392556047410368,3029705119395130885226792584254836354378167241509925157314730324597715276030763898946170699235560464572978809541670831653216827094966167552⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P381

end MigrationWitness
