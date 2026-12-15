import Migration.CubicPlan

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

open Twin
variable {a : Archive} {b : ℕ → Account} {q w : ℕ → ℝ} {small : a.Small}
  {i : ℕ} {s : ℝ}

/-- Only the shape side of the comparison. -/
structure Geometry (P : ℕ → Panel) (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  joint : ∀ i ≤ 453, Continuous (Function.uncurry (u i))
  rows : ∀ i ≤ 453, ∀ s ∈ Ioo 0 (P i).S, Nonempty (Square.Uniform (referenceRoot i) (u i s))
  adjacent : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ l ≤ 453, ∀ v ∈ Icc 0 (P l).S,
    (P i).t s ≤ (P l).t v → (P l).t v-(P i).t s ≤ 16^4 * HeatBudget.span (referenceRoot i) →
    Panel.Nearby (P l) (u l v) (referenceRoot i) (referenceRoot l) v
  projection : Panel.CloseLaunch P referenceRoot u

variable (t : a.CheckedPath small b q w)
namespace CheckedPath
include t

theorem strict (inc : MeshLimits) (short : ∀ j ≤ 453, (a.tail j).length ≤ 15)
    {u : ℕ → ℝ → ℝ → ℝ} (test : Geometry (a.P small) u) :
    StrictMigration ((a.P small 453).t (a.P small 453).S) := by
  have p := t.plan inc
  have d : Panel.Wide (a.P small) referenceRoot u :=
    ⟨mesh_roots,Panel.archive_upper t.scalar,test.adjacent⟩
  have data := d.make_data test.projection test.joint test.rows
  have imp := p.improves_value d data (mesh_source p d (t.peaks short))
    t.affordable test.projection
  have tubes := p.tested_tubes (data.gate p root_positive) (p.upgrade d.scales imp)
  obtain ⟨sc,top⟩ := a.terminal small t.scalar
  refine migration_of_panels (n:=453) (a.P small) (d:=Panel.allowance)
    ?_ (a.aligned small) p.zero sc top ?_ (AngularPiece.scale _ _)
    (a.base small) (a.raw small)
  · intro j hj
    have z := p.paid j hj
    have g := Panel.growth (a.P small) referenceRoot (j:=j) p.zero
      (fun _ hi => p.clocks _ (hi.trans hj)) (fun _ hi => p.joins _ (hi.trans_le hj))
      (tubes j hj)
    exact (a.P small j).rms z.1 g z.2.1 z.2.2
  · exact Panel.full_allowance.le.trans (by norm_num)

end CheckedPath
end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.strict
