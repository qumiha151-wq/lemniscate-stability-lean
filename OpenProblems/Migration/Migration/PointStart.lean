import Migration.PointStep

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed.Seed ExactInitial.Packed.Support

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem factor_sum : moment false (-224) fac = (212333101085605,174359981940854) :=
  by decide +kernel

theorem initial_height :
    5652427/10^8 ≤ Seed.anchor.im ∧ Seed.anchor.im ≤ 5652428/10^8 := by
  have eq : Seed.factor 0 = zpair (212333101085605,174359981940854)/(2:ℂ)^52 := by
    change fac.signal (-224) 0/(2:ℂ)^52=_
    rw [at_origin,factor_sum]
  unfold Seed.anchor heightZero
  rw [Seed.roof,Seed.reverse_factor,eq]
  norm_num [zpair,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.initial_height
