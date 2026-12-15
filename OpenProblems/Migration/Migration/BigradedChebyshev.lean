import Migration.BigradedCarrier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The derivative of T_j divided by j, with a zero term at j=0.
This recurrence stays valid at both ends of [-1,1]. -/
def second (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => 2*pathCheb (j+1) y + second y j

theorem recur (y : ℝ) (j : ℕ) :
    second y (j+2) = 2*y*second y (j+1)-second y j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [second,pathCheb]
  | one => simp [second,pathCheb];ring
  | more j h _ =>
    rw [second,show pathCheb (j+2+1) y = 2*y*pathCheb (j+2) y-pathCheb (j+1) y by rw [pathCheb],
      show second y (j+2+1) = 2*pathCheb (j+2) y + second y (j+1) by rw [second]]
    have k := show second y (j+2) = 2*pathCheb (j+1) y + second y j by rw [second]
    linear_combination h + k

theorem path_deriv (y : ℝ) (j : ℕ) :
    HasDerivAt (pathCheb j) (j*second y j) y := by
  induction j using Nat.twoStepInduction with
  | zero => simpa [pathCheb] using hasDerivAt_const y (1:ℝ)
  | one => simpa [second,pathCheb] using hasDerivAt_id' y
  | more j u v =>
    rw [pathCheb]
    refine ((((hasDerivAt_id' y).const_mul 2).mul v).sub u).congr_deriv ?_
    push_cast
    have h := recur y j
    have k := show second y (j+2) = 2*pathCheb (j+1) y + second y j by rw [second]
    linear_combination -((j:ℝ)+1)*h - k

theorem carrier_cos (j : ℕ) (t : ℝ) :
    carrier (j:ℤ) t + carrier (-(j:ℤ)) t = (2:ℂ)*(pathCheb j (Real.cos t):ℂ) := by
  rw [pathCheb_cos,carrier_trig,carrier_trig,Int.cast_neg,Int.cast_natCast,neg_mul,Real.cos_neg,
    Real.sin_neg,Complex.ofReal_neg]
  ring

theorem path_smooth_all (j : ℕ) : ContDiff ℝ ∞ (pathCheb j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_id
  | more n a b => exact ((contDiff_const.mul contDiff_id).mul b).sub a

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.path_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.carrier_cos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.path_smooth_all
