import Migration.CompactTestStep

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Lane

def mask (w n : ℕ) := (copies (w+1) 1 n).toNat

theorem mask_eq (w n : ℕ) : mask w n = repeatOne w n := by
  have h : pieces (w+1) 1 n = (repeatOne w n:ℤ) := by
    induction n with
    | zero => simp [pieces]
    | succ n a =>
      rw [pieces,a,repeat_succ,Int.shiftLeft_eq,radix]
      push_cast
      ring
  rw [mask,copies_eq,h,Int.toNat_natCast]

def digits (w r : ℕ) (x : ℤ) :=
  let v := (x+((r <<< w:ℕ):ℤ)).toNat
  let u := signs w v r
  v &&& ((u <<< w)-u)

theorem digits_eq (w n : ℕ) (x : ℤ) :
    digits w (mask w n) x = part w n x := by
  have e : (x + (((repeatOne w n) <<< w:ℕ):ℤ)).toNat = (Lane.offset w n x).toNat := by
    rw [Nat.shiftLeft_eq,Lane.offset]
    push_cast
    ring
  have r (u : ℕ) : (u <<< w) - u = (2^w-1)*u := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,one_mul,mul_comm]
  simp only [digits,mask_eq,e,r,part,Lane.positive]

def charge (w : ℕ) (p : Stats) :=
  let r := mask w (p.deg+1)
  (digits w r p.val+digits w r (-p.val)) % ((1 <<< (w+1):ℕ)-1)

theorem charge_eq (w : ℕ) (p : Stats) : charge w p = Lane.charge w p := by
  simp only [charge,digits_eq,Lane.charge,absSum]

def test (e : Error) (p : StatsPair) :=
  Lane.ok e.w p && decide (charge e.w p.1 + charge e.w p.2 ≤ e.cap)

theorem test_eq (e : Error) (p : StatsPair) : test e p = Fast.test e p := by
  simp only [test,Fast.test,charge_eq,Lane.total]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.mask_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.digits_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.charge_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.test_eq
