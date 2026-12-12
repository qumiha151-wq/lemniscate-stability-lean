import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT9P0 : count angleT9P0=⟨155229,399291455,1030163726553,2658150082547015,5276,96856586787872,0,399291455,155229,0,0⟩ := by decide +kernel
theorem order_angleT9P0 : Band 0 3698 angleT9P0 :=
  ordered_ok (by decide +kernel)
theorem countT9 : count angleT9 = ⟨155229,399291455,1030163726553,2658150082547015,5276,96856586787872,0,399291455,155229,0,0⟩ := by
  unfold angleT9
  simp only [count_append, count,scan_angleT9P0]
  decide +kernel
theorem bandT9 : Band 0 3698 angleT9 := by
  have combined := (Band.join order_angleT9P0 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
