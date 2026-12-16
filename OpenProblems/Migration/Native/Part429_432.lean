import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P432
def rawL : Nat := angleNat% "packed/p432/l.bin"
def rawR : Nat := angleNat% "packed/p432/r.bin"
def rawQ : Nat := angleNat% "packed/p432/q.bin"
def rawB : Nat := angleNat% "packed/p432/b.bin"
def rawP : Nat := angleNat% "packed/p432/p.bin"
def rawMu : Nat := angleNat% "packed/p432/mu.bin"

def trial := piece 199 22 187 185 9987347139 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8036972387698680443017434719565195291722808364146913699411187002293396600452678509403077176067194970568431642398397902358656,1204407752533808057033458519913108391067768588778321226255527200056663370781844282017710402137485213799582812996389430018872058816,11289815139865628873557350277995624098330060986610052116800304208280907255240730558820897283938889070071845804815175347307410752160189470669312⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P432

namespace P431
def rawL : Nat := angleNat% "packed/p431/l.bin"
def rawR : Nat := angleNat% "packed/p431/r.bin"
def rawQ : Nat := angleNat% "packed/p431/q.bin"
def rawB : Nat := angleNat% "packed/p431/b.bin"
def rawP : Nat := angleNat% "packed/p431/p.bin"
def rawMu : Nat := angleNat% "packed/p431/mu.bin"

def trial := piece 199 22 188 187 9747593258 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨13265518969578719919093065075056742794889988136952068474664515155188826788154596590601418623624471662342055374173785075451904,2014452531372657178336844093212765322369925756227196740670856270986292938157326016865646083099907345558953472763264105088920483136,10425937840735941973859737097744765515624872360909978491498616881092964543284305373645923044654813400647223963446943988992518941527734428881920⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P431

namespace P430
def rawL : Nat := angleNat% "packed/p430/l.bin"
def rawR : Nat := angleNat% "packed/p430/r.bin"
def rawQ : Nat := angleNat% "packed/p430/q.bin"
def rawB : Nat := angleNat% "packed/p430/b.bin"
def rawP : Nat := angleNat% "packed/p430/p.bin"
def rawMu : Nat := angleNat% "packed/p430/mu.bin"

def trial := piece 199 22 189 188 9577742412 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨19353018115344336080956156667215562329969347221761756040169568778342930692061040613640600676344778261297625712414744968474880,3007099318402372673301474832932794108225578405006672801318506496119248715100727084363831198345028382980916934330342356502941864480,10834809564420425226165507288367227079060804181240889298505199346611912238485187953828256624592592984517031519016561829561052184451147632507904⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P430

namespace P429
def rawL : Nat := angleNat% "packed/p429/l.bin"
def rawR : Nat := angleNat% "packed/p429/r.bin"
def rawQ : Nat := angleNat% "packed/p429/q.bin"
def rawB : Nat := angleNat% "packed/p429/b.bin"
def rawP : Nat := angleNat% "packed/p429/p.bin"
def rawMu : Nat := angleNat% "packed/p429/mu.bin"

def trial := piece 199 22 191 189 9463298969 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨26963389887409686680889655059988092456384982488846990712513942751513669974366256945920600207420935940688588971401460368024960,4227073219689617927898425756426990811048870739154566206692109254229117578277221960780355588086419225114185777778142597385106089344,8582677723695068051041665436178048348141761612654567278359417942476286201225209058535716280939621895215563868711811606915916374939937306608640⟩
theorem actual : trial.Checks (limits.errors 703 199) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P429

end MigrationWitness
