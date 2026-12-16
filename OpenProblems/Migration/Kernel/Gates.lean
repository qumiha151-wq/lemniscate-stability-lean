import Wire
import Migration.AssemblyBoundary

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open SpectralCap ProductTest Wire
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def dense : ℕ → ℕ → ℕ → Table
  | 0,_,a => .entry (cell 64 0 a) (cell 64 1 a)
  | k+1,n,a =>
    if n≤1 then .entry (cell 64 0 a) (cell 64 1 a)
    else let j := n/2
         .join j (dense k j (a &&& ((1 <<< (128*j))-1))) (dense k (n-j) (a >>> (128*j)))
def E453 : Assembly.Boundary := ⟨row 100 (angleNat% "ends/e453.bin") 0,160037042508067803460,-51904153539186173737⟩
def E454 : Assembly.Boundary := ⟨row 100 (angleNat% "ends/e454.bin") 0,160032324412633687456,-51904034829643387257⟩

end MigrationWitness
