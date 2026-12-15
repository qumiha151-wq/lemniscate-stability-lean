import Migration.BigradedPair
import Migration.BigradedReadout

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Columns are spaced two spatial frequencies apart. The integers
k and l compensate the possibly negative low frequencies. -/
def Codes (W : ℕ) (t x : ℝ) (k l : ℤ) (d : ℕ) (p : Pair) (z : ℂ) :=
  Enc W d (carrier 2 x) (carrier 1 t) p (carrier k x*carrier l t*z)

namespace Codes
variable {W d e w : ℕ} {k l m n : ℤ} {t x : ℝ} {p q : Pair} {z y : ℂ}

theorem value (h : Codes W t x k l d p z) (s : d < W)
    (b : Lane.ok w (summaryPair (w+1) p) = true) :
    ‖z‖ ≤ (Lane.total w (summaryPair (w+1) p):ℝ) := by
  obtain ⟨a,c,r,i,h⟩ := h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp b
  have e := congrArg norm h
  rw [norm_mul,norm_mul,carrier_unit,carrier_unit,one_mul,one_mul] at e
  rw [e,Lane.total,Nat.cast_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact add_le_add (r.bound (p:=p.1) s (carrier_unit ..) (carrier_unit ..) u)
    (i.bound (p:=p.2) s (carrier_unit ..) (carrier_unit ..) v)

theorem mono (h : Codes W t x k l d p z) (g : d ≤ e) : Codes W t x k l e p z :=
  Enc.mono h g

theorem add (h : Codes W t x k l d p z) (g : Codes W t x k l e q y) :
    Codes W t x k l (max d e) (pairAdd p q) (z+y) := by
  unfold Codes; rw [mul_add]
  exact Enc.add h g

theorem neg (h : Codes W t x k l d p z) :
    Codes W t x k l d (pairNeg p) (-z) := by
  unfold Codes; rw [mul_neg]
  exact Enc.neg h

theorem mul (h : Codes W t x k l d p z) (g : Codes W t x m n e q y) :
    Codes W t x (k+m) (l+n) (d+e) (pairMul p q) (z*y) := by
  unfold Codes
  rw [carrier_add,carrier_add,show carrier k x * carrier m x * (carrier l t * carrier n t) * (z*y) =
    carrier k x*carrier l t*z*(carrier m x*carrier n t*y) by ring]
  exact Enc.mul h g

theorem scale (h : Codes W t x k l d p z) (a : ℤ) :
    Codes W t x k l d (pairScale a p) ((a:ℂ)*z) := by
  unfold Codes
  rw [mul_left_comm]
  exact Enc.scale h a

theorem const (a b : ℤ) :
    Codes W t x 0 0 0 (.scalar a,.scalar b) ((a:ℂ)+(b:ℂ)*Complex.I) := by
  simpa only [Codes,carrier_zero,one_mul] using
    (Enc.const (W:=W) (X:=carrier 2 x) (Y:=carrier 1 t) a b)

theorem scalar (a : ℤ) : Codes W t x 0 0 0 (pairScalar a) (a:ℂ) := by
  simpa only [Codes,carrier_zero,one_mul] using
    (Enc.scalar (W:=W) (X:=carrier 2 x) (Y:=carrier 1 t) a)

private theorem twice (i : ℕ) (x : ℝ) :
    carrier (2*i) x = (carrier 2 x)^i := by
  induction i with
  | zero => simp
  | succ i h => rw [Nat.cast_succ,mul_add,mul_one,carrier_add,h,pow_succ]

theorem shift (h : Codes W t x k l d p z) (i j : ℕ) :
    Codes W t x (k+2*i) (l+j) (d+i) (pairShift (i+W*j) p) z := by
  unfold Codes
  rw [carrier_add,carrier_add,twice,carrier_nat j,show
    carrier k x * carrier 2 x ^ i * (carrier l t * carrier 1 t ^ j)*z =
    carrier k x*carrier l t*z*(carrier 2 x^i*carrier 1 t^j) by ring]
  exact Enc.shift h i j

end Codes

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.shift
