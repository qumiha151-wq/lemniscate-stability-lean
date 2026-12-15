import Migration.DirectWide

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A reflected angular path with small normal defect produces a
global smooth elastic evolution that crosses a line. -/
theorem MirrorPath.migration {P : ℕ → Panel} {k : ℕ → ℝ}
    (h : MirrorPath P k) (ends : Ends P 453) : (P 453).Crosses := by
  have p := h.plan
  have imp := p.improves_value h.wide h.data h.source h.affordable h.projection
  have tubes := p.tested_tubes (h.data.gate p h.positive) (p.upgrade h.wide.scales imp)
  refine ends.crosses (d:=allowance) ?_ h.joins h.zero
    (full_allowance.le.trans (by norm_num))
  intro j hj
  have z := p.paid j hj
  have g := growth P k (j:=j) p.zero
    (fun _ hi => p.clocks _ (hi.trans hj)) (fun _ hi => p.joins _ (hi.trans_le hj)) (tubes j hj)
  exact (P j).rms z.1 g z.2.1 z.2.2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.migration
