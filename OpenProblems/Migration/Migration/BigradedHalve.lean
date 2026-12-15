import Migration.BigradedCarrier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Every internal shift is even. Dividing all those shifts by
two gives a table for the generator exp(2 i x). -/
def half : Table → Table
  | .entry r i => .entry r i
  | .join j a b => .join (j/2) (half a) (half b)

theorem half_extent (a : Table) : extent (half a) ≤ extent a/2 := by
  induction a with
  | entry => simp [half,extent]
  | join n a b h g =>
    simp only [extent,half,max_le_iff]
    have u := le_max_left (extent a) (n+extent b)
    have v := le_max_right (extent a) (n+extent b)
    omega

theorem signal_shift (k j : ℤ) (a : Table) (x : ℝ) :
    a.signal (k+j) x = carrier k x * a.signal j x := by
  induction a generalizing j with
  | entry r i => simp only [Table.signal,Table.wave_entry,carrier_add];ring
  | join n a b l r =>
    simp only [Table.signal,Table.wave_join,add_assoc,mul_add] at l r ⊢
    rw [l,r]

theorem signal_zero (k : ℤ) (a : Table) (x : ℝ) :
    a.signal k x = carrier k x * a.signal 0 x := by simpa only [add_zero] using signal_shift k 0 a x

theorem pair_join (n : ℕ) (a b : Table) :
    asPair (.join n a b) = pairAdd (asPair a) (pairShift n (asPair b)) := by
  simp only [asPair,Table.project,pairAdd,pairShift]
  rw [Table.project_const_index (fun r _ => r) b (0+n) 0,
    Table.project_const_index (fun _ i => i) b (0+n) 0]

theorem positive {a : Table} (o : oddOffsets a = true) (W : ℕ) (t x : ℝ) :
    Codes W t x 0 0 (extent (half a)) (asPair (half a)) (a.signal 0 x) := by
  induction a with
  | entry r i =>
    have y := Codes.const (W:=W) (t:=t) (x:=x) r i
    simp only [Table.signal,Table.wave_entry,carrier_zero,mul_one]
    exact y
  | join j a b l r =>
    simp only [oddOffsets,decide_eq_true_eq,Bool.and_eq_true] at o
    have y := (r o.2).shift (j/2) 0
    simp only [mul_zero,add_zero,zero_add,Nat.cast_zero,show 2*((j/2:ℕ):ℤ)=(j:ℤ) by omega] at y
    have z : Codes W t x 0 0 (j/2+extent (half b)) (pairShift (j/2) (asPair (half b)))
        (b.signal (0+j) x) := by
      rw [add_comm (j/2),zero_add,signal_zero]
      simpa only [Codes,carrier_zero,mul_one,one_mul] using y
    have e := (l o.1.2).add z
    rw [half,pair_join,extent]
    simpa only [Table.signal,Table.wave_join] using e

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.signal_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.positive
