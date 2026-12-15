import Migration.BigradedChebyshev
import Migration.BigradedRow

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def place (W j : ℕ) (p : Pair) := pairShift (W*j) p
def mode (W m j : ℕ) (p : Pair) :=
  pairAdd (place W (m+j) p) (place W (m-j) p)

def slopes (W m : ℕ) (p : Pair) : ℕ → Pair
  | 0 => pairScale 0 (place W m p)
  | 1 => place W m p
  | j+2 => pairAdd (mode W m (j+1) p) (slopes W m p j)

namespace Codes
variable {W d m j : ℕ} {t x : ℝ} {p q : Pair} {k l : ℤ} {z y : ℂ}

theorem plus (u : Codes W t x k l d p z) (v : Codes W t x k l d q y) :
    Codes W t x k l d (pairAdd p q) (z+y) := by simpa only [max_self] using u.add v

theorem sub (u : Codes W t x k l d p z) (v : Codes W t x k l d q y) :
    Codes W t x k l d (pairAdd p (pairNeg q)) (z-y) := by
  rw [sub_eq_add_neg]; exact u.plus v.neg

theorem delayed (u : Codes W t x k 0 d p z) (l : ℕ) :
    Codes W t x k l d (place W l p) z := by
  simpa [place] using u.shift 0 l

theorem cosine (u : Codes W t x k 0 d p z) (h : j ≤ m) :
    Codes W t x k m d (mode W m j p) (2*(pathCheb j (Real.cos t):ℂ)*z) := by
  have e := (u.delayed (m+j))
  have f := (u.delayed (m-j))
  unfold Codes at e f ⊢
  rw [Nat.cast_add,carrier_add] at e
  rw [Nat.cast_sub h,sub_eq_add_neg,carrier_add] at f
  rw [mode,←carrier_cos,show carrier k x * carrier (m:ℤ) t *
      ((carrier (j:ℤ) t + carrier (-(j:ℤ)) t)*z) =
    carrier k x * (carrier (m:ℤ) t * carrier (j:ℤ) t) * z +
    carrier k x * (carrier (m:ℤ) t * carrier (-(j:ℤ)) t)*z by ring]
  exact (e.add f).mono (by simp)

theorem slope (u : Codes W t x k 0 d p z) (h : j ≤ m) :
    Codes W t x k m d (slopes W m p j) ((second (Real.cos t) j:ℂ)*z) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simpa only [Int.cast_zero,slopes,second,Complex.ofReal_zero] using (u.delayed m).scale 0
  | one => simpa only [slopes,second,Complex.ofReal_one,one_mul] using u.delayed m
  | more j v _ =>
    rw [slopes,second,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul]
    exact (u.cosine (by omega)).plus (v (by omega))

end Codes

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.cosine
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.slope
