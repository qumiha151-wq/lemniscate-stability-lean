import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P115
def rawL : Nat := angleNat% "packed/p115/l.bin"
def rawR : Nat := angleNat% "packed/p115/r.bin"
def rawQ : Nat := angleNat% "packed/p115/q.bin"
def rawB : Nat := angleNat% "packed/p115/b.bin"
def rawP : Nat := angleNat% "packed/p115/p.bin"
def rawMu : Nat := angleNat% "packed/p115/mu.bin"

def trial := piece 1367 38 1345 1328 27852254 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨134882210848584393160016812931305214248438209397755328339969460887286133736760565157978708676473741004672,1000635534297059949927313998388270141172362016023325070883673700271863996442308932891594244209144881768268800736,1414483495359771334456159953724989099213768234085900192391309459671769789885668232611939367158581694687868915700447868928⟩
theorem actual : trial.Checks (limits.errors 703 1367) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P115

namespace P114
def rawL : Nat := angleNat% "packed/p114/l.bin"
def rawR : Nat := angleNat% "packed/p114/r.bin"
def rawQ : Nat := angleNat% "packed/p114/q.bin"
def rawB : Nat := angleNat% "packed/p114/b.bin"
def rawP : Nat := angleNat% "packed/p114/p.bin"
def rawMu : Nat := angleNat% "packed/p114/mu.bin"

def trial := piece 1375 38 1354 1345 26478020 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨151133819348193904251987418162420332742650722907314750408485889211024083422333741343745282222692527837440,1135537699138776081630676921938645522520233959851249008842324837150240702668503887471496689482996042315899805312,923706045350949955505154231737593873508100802528103072861739748669126030189828277370842580778870968318720066365747321856⟩
theorem actual : trial.Checks (limits.errors 703 1375) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P114

end MigrationWitness
