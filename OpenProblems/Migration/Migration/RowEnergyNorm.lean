import Migration.RowEnergyModes
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def region := (volume : Measure ℝ).restrict (Ioc 0 period)
def rms (f : ℝ → ℝ) := lpNorm f 2 region / Real.sqrt period

theorem mem {f : ℝ → ℝ} (c : Continuous f) : MemLp f 2 region :=
  (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
    ((c.norm.pow 2).intervalIntegrable 0 period).1

theorem nonneg (f : ℝ → ℝ) : 0 ≤ rms f :=
  div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _)

theorem square {f : ℝ → ℝ} (c : Continuous f) :
    rms f ^ 2 = (∫ x in (0:ℝ)..period, (f x)^2)/period := by
  have z : lpNorm f 2 region = Real.sqrt (∫ x in (0:ℝ)..period, (f x)^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      c.aestronglyMeasurable,Real.sqrt_eq_rpow,intervalIntegral.integral_of_le period_pos.le]
    simp [Real.norm_eq_abs,region]
  rw [rms,z,div_pow,Real.sq_sqrt,Real.sq_sqrt period_pos.le]
  exact intervalIntegral.integral_nonneg period_pos.le (fun x _ => sq_nonneg (f x))

theorem plus {f g : ℝ → ℝ} (c : Continuous f) :
    rms (fun x => f x+g x) ≤ rms f+rms g := by
  unfold rms
  rw [←add_div]
  exact div_le_div_of_nonneg_right (lpNorm_add_le (mem c) (by norm_num)) (Real.sqrt_nonneg _)

theorem scale (d : ℝ) (f : ℝ → ℝ) :
    rms (fun x => d*f x) = |d| * rms f := by
  change lpNorm (d • f) 2 region / Real.sqrt period = _
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,rms,mul_div_assoc]

theorem sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (c : ∀ i, Continuous (f i)) :
    rms (fun x => ∑ i, f i x) ≤ ∑ i, rms (f i) := by
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i from funext (fun x => (Finset.sum_apply _ _ _).symm)]
  simp only [rms,←Finset.sum_div]
  exact div_le_div_of_nonneg_right (lpNorm_sum_le (fun i _ => mem (c i)) (by norm_num))
    (Real.sqrt_nonneg _)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.mem
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.plus
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.sum
