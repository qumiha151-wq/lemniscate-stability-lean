import Migration.PackedTestPair

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (w W m : ℕ)

def delay (j : ℕ) (p : StatsPair) := shiftPair w (W*j) p
def wave (j : ℕ) (p : StatsPair) :=
  plusPair (delay w W (m+j) p) (delay w W (m-j) p)

def step (p : StatsPair) : ℕ → StatsPair
  | 0 => scalePair 0 (delay w W m p)
  | 1 => delay w W m p
  | j+2 => plusPair (step p j) (wave w W m (j+1) p)

def edge (c : ℤ) (p : StatsPair) :=
  plusPair (scalePair 2 (delay w W m p)) (scalePair c (wave w W m 1 p))

def extra (j : ℕ) (p : StatsPair) :=
  scalePair 4 (plusPair (wave w W m (j+2) p) (minusPair (wave w W m (affine j) p)))

def change (j : ℕ) (p : StatsPair) :=
  scalePair (-16) (plusPair (scalePair ((j+2:ℕ):ℤ) (step w W m p (j+2)))
    (minusPair (scalePair ((affine j:ℕ):ℤ) (step w W m p (affine j)))))

theorem delay_eq (j : ℕ) (p : Pair) :
    summaryPair w (place W j p) = delay w W j (summaryPair w p) := rfl

theorem wave_eq (j : ℕ) (p : Pair) :
    summaryPair w (Bigraded.mode W m j p) = wave w W m j (summaryPair w p) := rfl

theorem step_eq (p : Pair) (j : ℕ) :
    summaryPair w (slopes W m p j) = step w W m (summaryPair w p) j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j h _ => rw [slopes,add,wave_eq,h,step,plus_comm]

theorem edge_eq (c : ℤ) (p : Pair) :
    summaryPair w (endpoint W m c p) = edge w W m c (summaryPair w p) := rfl

theorem extra_eq (j : ℕ) (p : Pair) :
    summaryPair w (onTail W m j p) = extra w W m j (summaryPair w p) := rfl

theorem change_eq (j : ℕ) (p : Pair) :
    summaryPair w (onSlope W m j p) = change w W m j (summaryPair w p) := by
  rw [onSlope,scale,add,scale,neg,scale,step_eq,step_eq,change]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.step_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.change_eq
