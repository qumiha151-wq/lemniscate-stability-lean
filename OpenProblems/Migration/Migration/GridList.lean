import Migration.GridData

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {L : List Row} {i : ℕ}

theorem valid_at (h : valid L = true) (hi : i < L.length) : decent (atIndex L i) = true := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1.1
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      exact ih h.2 hi

theorem adjacent (h : valid L = true) (hi : i+1 < L.length) :
    9*(atIndex L i).2 ≤ 10*(atIndex L (i+1)).2 ∧
    9*(atIndex L (i+1)).2 ≤ 10*(atIndex L i).2 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hi
      | cons y ys => exact of_decide_eq_true h.1.2
    | succ i =>
      rw [List.length_cons,Nat.succ_lt_succ_iff] at hi
      exact ih h.2 hi

theorem totals (f : Row → ℕ) (l : List Row) :
    ∑ i ∈ Finset.range l.length, f (atIndex l i) = total f l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ',total,add_comm,←ih]
    rfl

abbrev slot (j : ℕ) := atIndex rows j

theorem safe (hi : i ≤ 453) :
    0 < (slot i).1 ∧ 256 ≤ (slot i).2 ∧ (slot i).2 ≤ 16832 ∧
      scale ≤ 100*fee (slot i) ∧ 4*fee (slot i) ≤ scale :=
  of_decide_eq_true (valid_at certified (i:=i) (by rw [count];omega))

theorem neighboring (hi : i < 453) :
    9*(slot i).2 ≤ 10*(slot (i+1)).2 ∧ 9*(slot (i+1)).2 ≤ 10*(slot i).2 :=
  adjacent certified (by rw [count];omega)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.valid_at
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.adjacent
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.totals
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.safe
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.neighboring
