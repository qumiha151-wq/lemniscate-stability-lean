import Migration.FastTimeFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def val (b : Bool) (p : StatsPair) : ℤ := if b then p.1.val else p.2.val

variable (w W m : ℕ)

def center : ℤ := 2^(w*(W*m))
def side (j : ℕ) : ℤ := 2^(w*(W*(m+j)))+2^(w*(W*(m-j)))

def step : ℕ → ℤ
  | 0 => 0
  | 1 => center w W m
  | j+2 => step j + side w W m (j+1)

theorem val_add (b : Bool) (p q : StatsPair) :
    val b (plusPair p q) = val b p + val b q := by cases b <;> rfl

theorem val_minus (b : Bool) (p : StatsPair) :
    val b (minusPair p) = -val b p := by cases b <;> rfl

theorem val_scale (b : Bool) (k : ℤ) (p : StatsPair) :
    val b (scalePair k p) = k * val b p := by cases b <;> rfl

theorem val_zero (b : Bool) : val b (Fast.val 0) = 0 := by cases b <;> rfl

theorem val_delay (b : Bool) (j : ℕ) (p : StatsPair) :
    val b (Fast.delay w W j p) = val b p * 2^(w*(W*j)) := by
  cases b <;> simp [val,Fast.delay,shiftPair,Stats.shift,Int.shiftLeft_eq]

theorem val_wave (b : Bool) (j : ℕ) (p : StatsPair) :
    val b (Fast.wave w W m j p) = val b p * side w W m j := by
  rw [Fast.wave,val_add,val_delay,val_delay,side,mul_add (val b p)]

theorem val_step (b : Bool) (p : StatsPair) (j : ℕ) :
    val b (Fast.step w W m p j) = val b p * step w W m j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Fast.step,val_scale,zero_mul,step,mul_zero]
  | one => rw [Fast.step,val_delay,step,center]
  | more j h _ => rw [Fast.step,val_add,h,val_wave,step,mul_add]

theorem val_change (b : Bool) (j : ℕ) (p : StatsPair) :
    val b (Fast.change w W m j p) =
    (-16*((j+2:ℕ):ℤ)*val b p)*step w W m (j+2) +
    (16*((affine j:ℕ):ℤ)*val b p)*center w W m := by
  simp only [Fast.change,val_scale,val_add,val_minus,val_step]
  unfold affine
  split <;> simp only [step, Nat.cast_zero, Nat.cast_one] <;> ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.val_delay
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.val_wave
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.val_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.val_change
