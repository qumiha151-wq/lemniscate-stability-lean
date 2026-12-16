import Migration.FastRateBounds

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Backward sums with separate carries for the two parities. -/
structure State where
  lo : StatsPair
  hi : StatsPair
  constant : StatsPair
  rows : List Pieces

variable (w W m : ℕ)

def sweep (k : ℕ) : List StatsPair → State
  | [] => ⟨Fast.val 0,Fast.val 0,Fast.val 0,[]⟩
  | p::ps =>
    let z := sweep (k+1) ps
    let a := plusPair z.hi (scalePair (-16*((k+2:ℕ):ℤ)) p)
    let b := plusPair z.constant (scalePair (16*((affine k:ℕ):ℤ)) p)
    ⟨a,z.lo,b,Pieces.wave W m (k+1) a::z.rows⟩

def stateValue (b : Bool) (k : ℕ) (z : State) :=
  val b z.lo * step w W m k + val b z.hi * step w W m (k+1) +
    val b z.constant * center w W m + val b (collect w z.rows)

theorem sweep_eq (b : Bool) (k : ℕ) (xs : List StatsPair) :
    stateValue w W m b k (sweep W m k xs) = val b (direct w W m k xs) := by
  induction xs generalizing k with
  | nil => simp only [sweep,stateValue,collect,direct,val_zero,zero_mul,add_zero]
  | cons p ps h =>
    rw [direct,val_add,←h,val_change]
    simp only [sweep,stateValue,collect,Pieces.wave_value,val_add,val_wave,val_scale,
      step]
    ring

def raw (xs : List StatsPair) :=
  let z := sweep W m 0 xs
  plusPair (Fast.delay w W m (plusPair z.hi z.constant)) (Pieces.value w (tree w z.rows))

theorem raw_eq (b : Bool) (xs : List StatsPair) :
    val b (raw w W m xs) = val b (direct w W m 0 xs) := by
  rw [←sweep_eq]
  simp only [raw,tree_value,stateValue,step,zero_add,mul_zero,val_add,val_delay,center]
  ring

def fast (xs : List StatsPair) :=
  attach (bounds W m 0 xs) (raw w W m xs)

theorem restore (p q : StatsPair) (h : ∀ b, val b q = val b p) : attach (erase p) q = p := by
  have a : q.1.val = p.1.val := h true
  have c : q.2.val = p.2.val := h false
  simp [attach,erase,a,c]

theorem fast_eq (xs : List StatsPair) : fast w W m xs = direct w W m 0 xs := by
  rw [fast,bounds_eq]
  exact restore _ _ (fun b => raw_eq _ _ _ b _)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.sweep_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.raw_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.restore
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.fast_eq
