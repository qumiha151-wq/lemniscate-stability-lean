import Migration.TimeDataEnds

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def zeroRow : Table → ℤ
  | .entry r _ => 2*r
  | .join _ a b => zeroRow a + zeroRow b

theorem zero_value (k : ℤ) (p : Table) : 2*(p.signal k 0).re = (zeroRow p:ℝ) := by
  induction p generalizing k with
  | entry r i =>
    simp [Table.signal,Table.wave_entry,carrier,zeroRow]
  | join j a b l r =>
    unfold Table.signal at l r
    rw [Table.signal,Table.wave_join,Complex.add_re,mul_add,l,r,zeroRow,Int.cast_add]

theorem real_zero (p : Table) : realPart p 0 = (zeroRow p:ℝ) := zero_value _ _

def sample (p : Arc) (j : ℕ) (a : Coeff (p.tail.length+1)) :=
  decide (zeroRow (jet p.l j) = value a (-1)) &&
  decide (zeroRow (jet p.r j) = value a 1) &&
    Fast.all (fun i : Fin p.tail.length =>
      decide (zeroRow (jet (p.tail.get i) j) = a i.succ.succ))

theorem sample_eq {p : Arc} {j : ℕ} {a : Coeff (p.tail.length+1)}
    (h : sample p j a = true) (s : ℝ) :
    p.row j s 0 = data a s := by
  simp only [sample,Bool.and_eq_true,Fast.all_iff,decide_eq_true_eq] at h
  simp only [between,Arc.row,Arc.weight,real_zero,h.1.1,h.1.2,h.2]

variable {n m : ℕ}

theorem jet_value {p : Piece n m} {j : ℕ} {a : Coeff (p.a.tail.length+1)}
    (h : sample p.a j a = true) (s : ℝ) :
    p.q j s 0 = eval a unit s := by
  unfold Piece.q Piece.ang
  simp only [Arc.row_eq,sample_eq h,eval]

def evenSample (p : Piece n m) : Coeff m := fun j => zeroRow (p.p j)

theorem ramp_value (p : Piece n m) (s : ℝ) :
    p.P s 0 = eval (evenSample p) scaleA s := by
  simp only [Piece.P,field,realRow_zero,zero_value,eval,data,evenSample]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.zero_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.sample_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.jet_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.ramp_value
