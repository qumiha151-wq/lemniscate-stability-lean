import Migration.SlopeGrowth
import Migration.SlopeRatios
import Migration.MildFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive
variable {a : Archive} {small : a.Small} {u : ℕ → ℝ → ℝ → ℝ}

theorem mesh_roots (i : ℕ) (_hi : i ≤ 453) :
    4 ≤ referenceRoot i ∧ referenceRoot i ≤ 300 := by
  have r := Panel.row_bounds (453-i) (by omega)
  exact ⟨r.1,r.2.1⟩

theorem mesh_cost (a : Archive) (small : a.Small) :
    Panel.BillCap (a.P small) referenceRoot := by
  intro j hj
  unfold Panel.bill
  have w : (a.P small j).S = LabelRate.h (453-j) := a.widths small j hj
  rw [w]
  exact (Panel.row_bounds (453-j) (by omega)).2.2.1

theorem mesh_peak (z : Peaks (a.P small)) {j : ℕ} (hj : j ≤ 453)
    {v : ℝ} (hv : v ∈ Icc 0 (a.P small j).S) :
    Real.sqrt ((a.P small j).loadMass v/period) * 10^13 ≤ (referenceRoot j)^4 := by
  apply le_of_mul_le_mul_left _ (a.P small j).size
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (z j hj v hv) (by norm_num))
  have w : (a.P small j).S = LabelRate.h (453-j) := a.widths small j hj
  rw [w]
  exact (Panel.row_bounds (453-j) (by omega)).2.2.2

theorem mesh_source (p : Panel.Plan (a.P small) referenceRoot)
    (d : Panel.Wide (a.P small) referenceRoot u) (z : Peaks (a.P small)) :
    Panel.SmallSource (a.P small) referenceRoot := by
  intro i hi s hs j ij hj v hv pos short
  have mem := Ioo_subset_Icc_self hv
  have scale := (d.adjacent i hi s hs j hj v mem pos.le short).ratio
  have h := pow_le_pow_left₀ (root_positive j hj).le scale 4
  have q := p.expense_local d (a.mesh_cost small) ij hj hs mem short
  unfold Panel.amplitude
  have r := mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg ((a.P small j).loadMass v/period))
  linarith only [h,r,mesh_peak z hj mem,pow_pos (root_positive i hi) 4]

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.mesh_roots
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.mesh_cost
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.mesh_peak
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.mesh_source
