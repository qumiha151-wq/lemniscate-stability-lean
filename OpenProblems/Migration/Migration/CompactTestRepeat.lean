import Migration.CompactTestShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def pieces (d : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => x+(pieces d x j <<< d)

theorem pieces_add (d : ℕ) (x : ℤ) (j k : ℕ) :
    pieces d x (j+k) = pieces d x j + (pieces d x k <<< (d*j)) := by
  induction j with
  | zero => simp [pieces,Int.shiftLeft_eq]
  | succ j h =>
    rw [Nat.succ_add,pieces,h,pieces]
    simp only [Int.shiftLeft_eq,add_mul,Nat.mul_succ,pow_add]
    ring

/-- Concatenate repeated copies of a signed integer. The depth is
logarithmic even when the copies overlap. -/
def copies (d : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  if j=0 then 0 else
    let k := j/2
    let z := copies d x k
    let y := z+(z <<< (d*k))
    if j%2=0 then y else x+(y <<< d)
termination_by j
decreasing_by omega

theorem copies_eq (d : ℕ) (x : ℤ) (j : ℕ) : copies d x j = pieces d x j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [copies]
    by_cases a : j = 0
    · rw [if_pos a,a,pieces]
    rw [if_neg a]
    simp only [ih _ (show j/2 < j by omega),←pieces_add]
    split
    · exact congrArg (pieces d x) (by omega)
    · rw [←pieces]
      exact congrArg (pieces d x) (by omega)

theorem side (d : ℕ) (x : ℤ) (j : ℕ) :
    copies d x (j+2) = x + (copies d x j <<< d) + (x <<< (d*(j+1))) := by
  have a := pieces_add d x (j+1) 1
  rw [copies_eq,copies_eq]
  simpa only [pieces,Int.shiftLeft_eq,zero_mul,add_zero] using a

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.pieces_add
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.copies_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.side
