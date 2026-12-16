import Migration.RowEnergyModes

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.ResidualL2

theorem reflected (v : List Support.Row) (x : ℝ) :
    signal (v.map reflectRow) x = star (signal v x) := by
  change ((v.map reflectRow).map (fun r => signalRow r x)).sum =
    star ((v.map (fun r => signalRow r x)).sum)
  rw [List.map_map]
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons,List.sum_cons,star_add,Function.comp_apply,reflect_row,ih]

theorem full (t : Table) (x : ℝ) : signal (both t) x = (realPart t x:ℂ) := by
  have add (v u : List Support.Row) : signal (v++u) x = signal v x + signal u x := by
    simp only [signal,List.map_append,List.sum_append]
  have eq : signal (t.rows 1) x = t.signal 1 x := by
    unfold Table.signal Table.wave signal
    congr 1
  rw [both,add,reflected,eq,SpectralCap.realPart]
  apply Complex.ext <;> simp [two_mul]

theorem squares (t : Table) :
    energy (both t) = 2*(t.energy:ℤ) := by
  rw [energy,both,List.map_append,List.sum_append,List.map_map]
  simp only [Function.comp_def,reflectRow,neg_sq,Table.energy_rows,two_mul]

theorem parseval (t : Table) (h : ordered t = true) :
    (∫ x in (0:ℝ)..period, (realPart t x)^2) = period * (2*(t.energy:ℝ)) := by
  have a := signal_energy _ (distinct t h)
  simp only [full,Complex.norm_real,Real.norm_eq_abs,sq_abs,squares,
    Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at a
  rw [←a,←mul_assoc,mul_inv_cancel₀ period_pos.ne',one_mul]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.reflected
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.full
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.squares
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.parseval
