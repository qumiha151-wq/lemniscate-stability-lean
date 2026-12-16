import Migration.FastRateScalar

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (w W m : ℕ)

theorem erase_add (p q : StatsPair) :
    erase (plusPair p q) = plusPair (erase p) (erase q) := rfl

theorem erase_scale (k : ℤ) (p : StatsPair) :
    erase (scalePair k p) = scalePair k (erase p) := by
  simp [erase,attach,Fast.val,scalePair,Stats.mul,Stats.scalar]

theorem erase_minus (p : StatsPair) : erase (minusPair p) = minusPair (erase p) := rfl

theorem erase_delay (j : ℕ) (p : StatsPair) :
    erase (Fast.delay w W j p) = Fast.delay 0 W j (erase p) := by
  simp [erase,attach,Fast.delay,Fast.val,shiftPair,Stats.shift,Stats.scalar,Int.shiftLeft_eq]

theorem erase_step (p : StatsPair) (j : ℕ) :
    erase (Fast.step w W m p j) = Fast.step 0 W m (erase p) j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Fast.step,erase_scale,erase_delay,Fast.step]
  | one => rw [Fast.step,erase_delay,Fast.step]
  | more j h _ =>
    rw [Fast.step,erase_add,h,Fast.wave,erase_add,erase_delay,erase_delay,Fast.step,Fast.wave]

theorem erase_change (j : ℕ) (p : StatsPair) :
    erase (Fast.change w W m j p) = Compact.change 0 W m j (erase p) := by
  rw [Compact.change_eq]
  simp only [Fast.change,erase_scale,erase_add,erase_minus,erase_step]

def direct (k : ℕ) : List StatsPair → StatsPair
  | [] => Fast.val 0
  | p::ps => plusPair (direct (k+1) ps) (Fast.change w W m k p)

def bounds (k : ℕ) : List StatsPair → StatsPair
  | [] => Fast.val 0
  | p::ps => plusPair (bounds (k+1) ps) (Compact.change 0 W m k (erase p))

theorem bounds_eq (k : ℕ) (xs : List StatsPair) :
    bounds W m k xs = erase (direct w W m k xs) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs h => rw [bounds,direct,erase_add,erase_change,h]

theorem direct_eq {n : ℕ} (k : ℕ) (f : Fin n → StatsPair) :
    direct w W m k (List.ofFn f) = Fast.sum (fun i => Fast.change w W m (k+i.val) (f i)) := by
  induction n generalizing k with
  | zero => rw [List.ofFn_zero,direct,Fast.sum]
  | succ n ih =>
    rw [List.ofFn_succ,direct,ih,Fast.sum]
    simp only [Fin.val_succ,Fin.val_zero,add_zero,Nat.succ_add,Nat.add_succ]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.erase_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.erase_change
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.bounds_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.direct_eq
