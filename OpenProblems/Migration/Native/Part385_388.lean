import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P388
def rawL : Nat := angleNat% "packed/p388/l.bin"
def rawR : Nat := angleNat% "packed/p388/r.bin"
def rawQ : Nat := angleNat% "packed/p388/q.bin"
def rawB : Nat := angleNat% "packed/p388/b.bin"
def rawP : Nat := angleNat% "packed/p388/p.bin"
def rawMu : Nat := angleNat% "packed/p388/mu.bin"

def trial := piece 231 20 223 223 5507968949 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨76529738682577983562428582274440489643319698892543631112834066453876900290715314201237342152218647220333724361998158740480,16832521589535722647056220052014346880630935335176618365034749258063170388070619766275687983877035614029675599354781799924710368,10060933736577898115813105730260600774663372159465666595055529739823637438220673974809684649013856090908075823748454803145502966439998424064⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P388

namespace P387
def rawL : Nat := angleNat% "packed/p387/l.bin"
def rawR : Nat := angleNat% "packed/p387/r.bin"
def rawQ : Nat := angleNat% "packed/p387/q.bin"
def rawB : Nat := angleNat% "packed/p387/b.bin"
def rawP : Nat := angleNat% "packed/p387/p.bin"
def rawMu : Nat := angleNat% "packed/p387/mu.bin"

def trial := piece 231 20 225 223 5453532128 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨76247848134838570828194174105262986361947647517900438534904239436230725950156068850615062004513218257605460624901394523648,16841670023831143679936875028785478025248793675881859871893450169667007699310807288256297564857224797443406837046312920150512384,7660585435385762700939041606444822343311768155249492886734560074939226053408403863047653039119996747911320231712551870748532820874061651968⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P387

namespace P386
def rawL : Nat := angleNat% "packed/p386/l.bin"
def rawR : Nat := angleNat% "packed/p386/r.bin"
def rawQ : Nat := angleNat% "packed/p386/q.bin"
def rawB : Nat := angleNat% "packed/p386/b.bin"
def rawP : Nat := angleNat% "packed/p386/p.bin"
def rawMu : Nat := angleNat% "packed/p386/mu.bin"

def trial := piece 231 20 225 225 5403972584 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨76120056578609906553151444452731884657110950972961747767359519675384848530758758781762701216562029623002909121571956366336,16716725405470940816222809458764561145788984003434916958676515375554320148816549745176271136367819813799206893257178609527728544,4633709855523400992573079832105962977834207599998483123232297854402126682358143270736369186210965193525866207436073832578798853249775292416⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P386

namespace P385
def rawL : Nat := angleNat% "packed/p385/l.bin"
def rawR : Nat := angleNat% "packed/p385/r.bin"
def rawQ : Nat := angleNat% "packed/p385/q.bin"
def rawB : Nat := angleNat% "packed/p385/b.bin"
def rawP : Nat := angleNat% "packed/p385/p.bin"
def rawMu : Nat := angleNat% "packed/p385/mu.bin"

def trial := piece 231 20 225 225 5358000632 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨71994114067229143304981371891594100061527186718664389847865117500916490145649004956098214799674514750439965645220531024896,15930238545184699950063027214845780372882929037975648914516444296041115121784878094901908517858621791850536774286525623042023872,4400535130483614146395172832271173448126434922962370848448995994774897594929507744628850536670912037473695064877568194553944448559749021696⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P385

end MigrationWitness
