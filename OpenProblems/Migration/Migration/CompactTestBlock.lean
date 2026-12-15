import Migration.CompactTestRepeat

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def block (w W m j : ℕ) (p : Stats) : Stats :=
  ⟨p.deg+W*(m+(j-1)),j*p.cap,
    copies (2*(w*W)) p.val j <<< (w*W*(m+1-j))⟩

theorem block_zero (w W m : ℕ) (p : Stats) : block w W m 0 p =
    (Stats.scalar 0).mul (Stats.shift w (W*m) p) := by
  simp [block,Stats.scalar,Stats.mul,Stats.shift,copies_eq,pieces,Int.shiftLeft_eq]

theorem block_one (w W m : ℕ) (p : Stats) : block w W m 1 p =
    Stats.shift w (W*m) p := by
  simp [block,Stats.shift,copies_eq,pieces,Int.shiftLeft_eq,mul_assoc]

theorem step_val {w W m j : ℕ} (x : ℤ) (a : j+2 ≤ m) :
    (copies (2*(w*W)) x (j+2) <<< (w*W*(m+1-(j+2)))) =
    (copies (2*(w*W)) x j <<< (w*W*(m+1-j))) +
    ((x <<< (w*(W*(m+(j+1)))))+(x <<< (w*(W*(m-(j+1))))) ) := by
  have h₁ : 2*(w*W)+w*W*(m+1-(j+2))=w*W*(m+1-j) := by
    rw [show m+1-j=2+(m+1-(j+2)) by omega]
    ring
  have h₂ : 2*(w*W)*(j+1)+w*W*(m+1-(j+2))=w*(W*(m+(j+1))) := by
    rw [show m+(j+1)=2*(j+1)+(m+1-(j+2)) by omega]
    ring
  have h₃ : w*W*(m+1-(j+2)) = w*(W*(m-(j+1))) := by
    rw [show m+1-(j+2)=m-(j+1) by omega,mul_assoc]
  rw [side]
  simp only [Int.shiftLeft_eq,add_mul,mul_assoc (copies _ _ _),mul_assoc x,←pow_add]
  rw [h₁,h₂,h₃]
  ring

theorem block_step {w W m j : ℕ} (p : Stats) (a : j+2 ≤ m) : block w W m (j+2) p =
    (block w W m j p).add ((Stats.shift w (W*(m+(j+1))) p).add
      (Stats.shift w (W*(m-(j+1))) p)) := by
  have u : p.deg+W*(m+(j-1)) ≤ p.deg+W*(m+(j+1)) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have v : p.deg+W*(m-(j+1)) ≤ p.deg+W*(m+(j+1)) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  simp only [block,Stats.shift,Stats.add,max_eq_left v,max_eq_right u,
    show j+2-1=j+1 by omega,step_val _ a]
  ring_nf

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.block_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.block_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.step_val
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.block_step
