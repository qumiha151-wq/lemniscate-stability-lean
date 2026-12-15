import Migration.SpectralCapCharge
import Migration.SpectralCapReverse

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The square is multiplied by a positive power of two to put
all three terms on the same integer scale. -/
structure Factor where
  g : Table
  c : ℕ
  shift : ℕ
  n : ℕ
  w : ℕ

namespace Factor
variable (a : Factor) (t : Table)

def err :=
  pairAdd (pairAdd (pairShift a.n (pairScalar (a.c:ℤ))) (realExpr a.n t))
    (pairNeg (pairScale (2^a.shift) (sqExpr a.n a.g)))

def info := summaryPair (a.w+1) (a.err t)

def accepts := decide (extent t + 1 ≤ a.n) && decide (extent a.g ≤ a.n) &&
  Lane.ok a.w (a.info t)

def cost := a.c + Lane.total a.w (a.info t)

theorem eval (h : a.accepts t = true) (x : ℝ) :
    evalAt (-(a.n:ℤ)) (a.err t) x =
    ((((a.c:ℝ) + realPart t x - 2^a.shift*‖a.g.signal 0 x‖^2):ℝ):ℂ) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [err,eval_add,eval_add,eval_shift (show -(a.n:ℤ)+a.n=0 by omega),eval_scalar,
    real_value h.1.1,eval_neg,eval_scale,sq_value h.1.2]
  push_cast
  ring

theorem lower (h : a.accepts t = true) (x : ℝ) :
    -(a.cost t:ℝ) ≤ realPart t x := by
  have r := Lane.total_bound (w:=a.w) (p:=a.err t) (Bool.and_eq_true_iff.mp h).2 (-(a.n:ℤ)) x
  rw [a.eval t h,Complex.norm_real,Real.norm_eq_abs] at r
  rw [cost,info,Nat.cast_add]
  linarith only [(abs_le.mp r).1,show 0 ≤ (2:ℝ)^a.shift*‖a.g.signal 0 x‖^2 by positivity]

theorem bound (o : oddOffsets t = true) (h : a.accepts t = true) (x : ℝ) :
    |realPart t x| ≤ (a.cost t:ℝ) := by
  have v := a.lower t h (x+Real.pi)
  rw [sign_change o] at v
  exact abs_le.mpr ⟨a.lower t h x,neg_le_neg_iff.mp v⟩

end Factor

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Factor.eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Factor.bound
