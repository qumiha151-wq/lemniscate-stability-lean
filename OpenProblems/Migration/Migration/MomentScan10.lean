import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT10P0 : count angleT10P0=⟨451,16771,689203,29616883,188,19518724,0,16771,451,0,0⟩ := by decide +kernel
theorem order_angleT10P0 : Band 0 3698 angleT10P0 :=
  ordered_ok (by decide +kernel)
theorem countT10 : count angleT10 = ⟨451,16771,689203,29616883,188,19518724,0,16771,451,0,0⟩ := by
  unfold angleT10
  simp only [count_append, count,scan_angleT10P0]
  decide +kernel
theorem bandT10 : Band 0 3698 angleT10 := by
  have combined := (Band.join order_angleT10P0 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
