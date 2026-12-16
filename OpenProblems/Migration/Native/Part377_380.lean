import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P380
def rawL : Nat := angleNat% "packed/p380/l.bin"
def rawR : Nat := angleNat% "packed/p380/r.bin"
def rawQ : Nat := angleNat% "packed/p380/q.bin"
def rawB : Nat := angleNat% "packed/p380/b.bin"
def rawP : Nat := angleNat% "packed/p380/p.bin"
def rawMu : Nat := angleNat% "packed/p380/mu.bin"

def trial := piece 239 20 226 226 5184077032 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3183455050892434066992092850830756884601910259050568193675893707514000618187162014597931676090284497986717935994221897728,743264994310074319435409311012813043647542264392073193682860301542979523723728389526993775368073514108491111429008437334710752,2862733985893775310638505363423115763142952654896132837684937430609994426220002823549708713894743727911004010186690825450685984297756241920⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P380

namespace P379
def rawL : Nat := angleNat% "packed/p379/l.bin"
def rawR : Nat := angleNat% "packed/p379/r.bin"
def rawQ : Nat := angleNat% "packed/p379/q.bin"
def rawB : Nat := angleNat% "packed/p379/b.bin"
def rawP : Nat := angleNat% "packed/p379/p.bin"
def rawMu : Nat := angleNat% "packed/p379/mu.bin"

def trial := piece 239 20 228 226 5159118014 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3028512830750871166543234515832671753431632258884603892119922693399697340511827960915180302327880740874173372313801324672,719024990749181254347950795823780890799909572437120500747177110249835258944497748440577636079730194732784869218096020313335616,2025116681519820071064037297711643327381940044892619472131233972325391705544524625925665160819101133806333930287334215731815831864802627072⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P379

namespace P378
def rawL : Nat := angleNat% "packed/p378/l.bin"
def rawR : Nat := angleNat% "packed/p378/r.bin"
def rawQ : Nat := angleNat% "packed/p378/q.bin"
def rawB : Nat := angleNat% "packed/p378/b.bin"
def rawP : Nat := angleNat% "packed/p378/p.bin"
def rawMu : Nat := angleNat% "packed/p378/mu.bin"

def trial := piece 239 22 228 228 5136483074 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3001731251543917662918809228242530425660011300715813355510872189429213892375635903941761680087890851123861332091213377536,706084960914390610841256437962305283768923410568927412552447557112816605519270404882460889145204020590278978956465937659363392,1241612912373496195472898324330167699022568426334705398580048875174510601536628648069742966885535435193485286348608103856942697486508642304⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P378

namespace P377
def rawL : Nat := angleNat% "packed/p377/l.bin"
def rawR : Nat := angleNat% "packed/p377/r.bin"
def rawQ : Nat := angleNat% "packed/p377/q.bin"
def rawB : Nat := angleNat% "packed/p377/b.bin"
def rawP : Nat := angleNat% "packed/p377/p.bin"
def rawMu : Nat := angleNat% "packed/p377/mu.bin"

def trial := piece 239 22 228 228 5116521357 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3021199725996464778892403140677023518327394844761740157732227358333159106557723844715808572945372091946628025304562575360,716333842121701797835848597625511479223255776862930826245520930834891590577634065780460466972230712334285996678631484798361504,1281874028779974267386462114884436327081003617725088272955666721524887481269665508631528116089666332205293846574851433147518644502529946624⟩
theorem actual : trial.Checks (limits.errors 703 239) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P377

end MigrationWitness
