import Migration.BigradedTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def gather : {n : ℕ} → (Fin n → Pair) → Pair
  | 0,_ => pairScalar 0
  | _+1,f => pairAdd (f 0) (gather (fun i => f i.succ))

namespace Codes
variable {W d e m j : ℕ} {t x : ℝ} {p q : Pair} {k l : ℤ} {z y : ℂ}

theorem zero : Codes W t x k l d (pairScalar 0) 0 := by
  unfold Codes;rw [mul_zero]
  simpa only [Int.cast_zero] using
    ((Enc.scalar (W:=W) (X:=carrier 2 x) (Y:=carrier 1 t) 0).mono (Nat.zero_le d))

theorem sum {n : ℕ} {f : Fin n → Pair} {g : Fin n → ℂ}
    (h : ∀ i : Fin n, Codes W t x k l d (f i) (g i)) :
    Codes W t x k l d (gather f) (∑ i, g i) := by
  induction n with
  | zero => rw [gather,Fin.sum_univ_zero];exact zero
  | succ n ih =>
    rw [gather,Fin.sum_univ_succ]
    exact (h 0).plus (ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) fun i => h i.succ)

theorem scale_real {r : ℝ} (u : Codes W t x k l d p (r:ℂ)) (a : ℤ) :
    Codes W t x k l d (pairScale a p) (((a:ℝ)*r:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_intCast]
  exact u.scale a

theorem join {n : ℕ} {f : Fin n → Pair} {g : Fin n → ℝ}
    (h : ∀ i : Fin n, Codes W t x k l d (f i) (g i:ℂ)) :
    Codes W t x k l d (gather f) ((∑ i, g i : ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  exact sum h

theorem space (u : Codes W t x k l d p z) (j : ℕ) :
    Codes W t x (k+2*j) l (d+j) (pairShift j p) z := by
  simpa only [Nat.cast_zero,mul_zero,add_zero] using u.shift j 0

theorem time (u : Codes W t x k l d p z) (j : ℕ) :
    Codes W t x k (l+j) d (place W j p) z := by
  simpa only [place,Nat.cast_zero,mul_zero,add_zero,zero_add] using u.shift 0 j

end Codes

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.join
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.time
