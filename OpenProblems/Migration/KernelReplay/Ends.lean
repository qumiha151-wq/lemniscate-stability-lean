import Support000_001
import Support452_453

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded
open Migration.Rolling Migration.Rolling.Numeric
open Migration.Rolling.Replay
open AngleRecovery.Parametric.AngularPiece.Discount
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 95

namespace Verification

def entrance := boundary S000.a.l S000.y
def exitGate := boundary S453.a.r S453.x
def restored : Assembly.Boundary := ⟨SpectralCap.origin,entrance.r,entrance.z⟩
def remaining : Table := (⟨99,wide% "sides/error.bin"⟩ : End).table

theorem same_signal (u v : Table) (h : u.rows 1 = v.rows 1) (s : ℝ) :
    realPart u s = realPart v s := by
  have e : u.signal 1 s = v.signal 1 s :=
    congrArg (fun t => Assembly.synth t s) h
  rw [SpectralCap.realPart,SpectralCap.realPart,e]

theorem same_angle (a : ℝ) : entrance.angle a = restored.angle a := by
  have e : entrance.t.rows 1 = SpectralCap.origin.rows 1 := by decide +kernel
  funext x
  simp only [Assembly.Boundary.angle,same_signal _ _ e,restored]

theorem endpoints : Assembly.Endpoints exitGate entrance := by
  have b : Assembly.Endpoints exitGate restored :=
    Assembly.endpoints (q:=remaining) (by decide +kernel)
  exact ⟨fun a => (same_angle _).trans (b.start a),b.target,b.rs,b.zs,b.re,b.ze⟩

#print axioms endpoints

end Verification
