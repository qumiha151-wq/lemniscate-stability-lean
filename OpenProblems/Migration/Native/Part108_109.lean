import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P109
def rawL : Nat := angleNat% "packed/p109/l.bin"
def rawR : Nat := angleNat% "packed/p109/r.bin"
def rawQ : Nat := angleNat% "packed/p109/q.bin"
def rawB : Nat := angleNat% "packed/p109/b.bin"
def rawP : Nat := angleNat% "packed/p109/p.bin"
def rawMu : Nat := angleNat% "packed/p109/mu.bin"

def trial := piece 1391 38 1370 1374 22433221 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨145048779431243323828360105385634971825559362870900510825929834346268364016002998798190765805131157868544,1149177923001318249400692175001243342605057845143667632970198545072754093561089378653355913772295659597077968384,427251970853847446538809377896444976944207845558450537173065865865616333243797166457866699250611188988682605794955145728⟩
theorem actual : trial.Checks (limits.errors 703 1391) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P109

namespace P108
def rawL : Nat := angleNat% "packed/p108/l.bin"
def rawR : Nat := angleNat% "packed/p108/r.bin"
def rawQ : Nat := angleNat% "packed/p108/q.bin"
def rawB : Nat := angleNat% "packed/p108/b.bin"
def rawP : Nat := angleNat% "packed/p108/p.bin"
def rawMu : Nat := angleNat% "packed/p108/mu.bin"

def trial := piece 1383 38 1364 1370 22135933 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨223570513413420131831543204000618306536066603656846709261317233133031354831806970654012646631459456656000,1760340367911715994649618755661725663038592595150517547906047028061513026600561448388027668300139818592042184192,429923470245568876705342190864150418585968247500344503504795714623311178676002358051205039031021446407748203456282904064⟩
theorem actual : trial.Checks (limits.errors 703 1383) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P108

end MigrationWitness
