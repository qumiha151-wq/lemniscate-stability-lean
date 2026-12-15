import Migration.CompactTestBlock

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def fastStep (w W m : ℕ) (p : StatsPair) (j : ℕ) :=
  if j ≤ m then (block w W m j p.1,block w W m j p.2)
  else Fast.step w W m p j

theorem step_eq (w W m : ℕ) (p : StatsPair) (j : ℕ) :
    fastStep w W m p j = Fast.step w W m p j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [fastStep,Nat.zero_le,if_true,block_zero]
    rfl
  | one =>
    rw [fastStep]
    split
    · rw [block_one,block_one];rfl
    · rfl
  | more j h _ =>
    by_cases a : j+2 ≤ m
    · rw [Fast.step,←h,fastStep,fastStep,if_pos a,if_pos (show j ≤ m by omega)]
      rw [block_step _ a,block_step _ a]
      rfl
    · rw [fastStep,if_neg a]

def change (w W m j : ℕ) (p : StatsPair) :=
  scalePair (-16) (plusPair (scalePair ((j+2:ℕ):ℤ) (fastStep w W m p (j+2)))
    (minusPair (scalePair ((affine j:ℕ):ℤ) (fastStep w W m p (affine j)))))

theorem change_eq (w W m j : ℕ) (p : StatsPair) :
    change w W m j p = Fast.change w W m j p := by
  simp only [change,step_eq,Fast.change]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.step_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.change_eq
