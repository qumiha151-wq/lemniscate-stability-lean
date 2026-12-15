import Migration.SpectralCapOdd

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def extent : Table → ℕ
  | .entry _ _ => 0
  | .join j a b => max (extent a) (j+extent b)

/-- Reflected conjugate, packed with its highest possible exponent n. -/
def flip (n : ℕ) : Table → Pair
  | .entry r i => pairShift n (.scalar r,.scalar (-i))
  | .join j a b => pairAdd (flip n a) (flip (n-j) b)

theorem flip_value {n : ℕ} {t : Table} (h : extent t ≤ n) (k : ℤ) (x : ℝ) :
    evalAt (-k-n) (flip n t) x = star (t.signal k x) := by
  induction t generalizing n k with
  | entry r i =>
    rw [flip,eval_shift (show -k-(n:ℤ)+n= -k by omega)]
    have e := reflect_row (k,r,i) x
    simpa only [evalAt,pairValue,value_scalar,reflectRow,signalRow,Table.signal,Table.wave_entry,
      mul_comm (carrier (-k) x)] using e
  | join j a b l r =>
    rw [extent,max_le_iff] at h
    rw [flip,eval_add,l h.1]
    have f := r (n:=n-j) (by omega) (k+j)
    rw [show -(k+j)-((n-j:ℕ):ℤ) = -k-n by omega] at f
    simp only [f,Table.signal,Table.wave_join,star_add]

def realExpr (n : ℕ) (t : Table) :=
  pairAdd (pairShift (n+1) (asPair t)) (flip (n-1) t)

theorem real_value {n : ℕ} {t : Table} (h : extent t+1 ≤ n) (x : ℝ) :
    evalAt (-(n:ℤ)) (realExpr n t) x = (realPart t x:ℂ) := by
  have f := flip_value (n:=n-1) (t:=t) (by omega) 1 x
  rw [show -(1:ℤ)-((n-1:ℕ):ℤ)= -(n:ℤ) by omega] at f
  rw [realExpr,eval_add,eval_shift (show -(n:ℤ)+((n+1:ℕ):ℤ)=1 by omega),eval_asPair,f,
    Complex.star_def,Complex.add_conj,realPart]

def sqExpr (n : ℕ) (g : Table) := pairMul (asPair g) (flip n g)

theorem sq_value {n : ℕ} {g : Table} (h : extent g ≤ n) (x : ℝ) :
    evalAt (-(n:ℤ)) (sqExpr n g) x = ((‖g.signal 0 x‖^2:ℝ):ℂ) := by
  rw [sqExpr,eval_mul (show -(n:ℤ)=0+(-0-n) by omega),eval_asPair,flip_value h,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.flip_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.real_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.sq_value
