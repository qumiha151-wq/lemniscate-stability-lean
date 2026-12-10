import Migration.FourierLaunchResidual
noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel.ExactInitial MigrationGeometry.RestartDuhamel.ExactInitial.Packed CrossRaw
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem launch0 (x : ℝ) : |initialAngle x-spatialField angle (2^57) 0 Real.pi 1 x|≤(800987250218542441007:ℝ)/denom := by
  apply error_bound residual x _ _ _ (value0 x)
  change (jetMass 0 residual:ℝ)≤_
  rw [mass0]
  norm_num [denom]
theorem value1 (x : ℝ) : series (residual.map diffMode) x=(denom:ℝ)*(rawSlope x-spatialField angle (2^57) 1 Real.pi 1 x) := slope_error angleBins residual value0 x
theorem launch1 (x : ℝ) : |rawSlope x-spatialField angle (2^57) 1 Real.pi 1 x|≤(1412545422808719047656296:ℝ)/denom := by
  apply error_bound (residual.map diffMode) x _ _ _ (value1 x)
  change (jetMass 1 residual:ℝ)≤_
  rw [mass1]
  norm_num [denom]
theorem value2 (x : ℝ) : series ((residual.map diffMode).map diffMode) x=(denom:ℝ)*(rawSecond x-spatialField angle (2^57) 2 Real.pi 1 x) := second_error angleBins residual value1 x
theorem launch2 (x : ℝ) : |rawSecond x-spatialField angle (2^57) 2 Real.pi 1 x|≤(3407254145519781375509995712:ℝ)/denom := by
  apply error_bound ((residual.map diffMode).map diffMode) x _ _ _ (value2 x)
  change (jetMass 2 residual:ℝ)≤_
  rw [mass2]
  norm_num [denom]
theorem launch_jet (x : ℝ) :
    |initialAngle x-spatialField angle (2^57) 0 Real.pi 1 x|<1/10^13 ∧
    |rawSlope x-spatialField angle (2^57) 1 Real.pi 1 x|<14/10^11 ∧
    |rawSecond x-spatialField angle (2^57) 2 Real.pi 1 x|<33/10^8 :=
  ⟨(launch0 x).trans_lt (by norm_num [denom]),(launch1 x).trans_lt (by norm_num [denom]),(launch2 x).trans_lt (by norm_num [denom])⟩
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
