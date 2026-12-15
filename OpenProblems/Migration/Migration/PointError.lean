import Migration.DiscountFinal
import Migration.LaurentPrimitiveCap

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Laurent

variable (p : AngularPiece) (s : ℝ)

theorem field_bound {A : ℝ} (a : 0 < A) (v : p.defectSize s ≤ A) :
    (∫ x in (0:ℝ)..period, ‖p.defectField s x‖) ≤ period*A := by
  have pp := period_pos
  have b := p.field_energy s
  change period⁻¹ * (∫ x in (0:ℝ)..period, ‖p.defectField s x‖^2) = _ at b
  have r := (inv_mul_le_iff₀ pp).mp (b.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) v 2))
  apply (rms_shift (p.defect_cont s).norm pp (mul_pos pp a) (le_refl 0) ?_).1
  linarith only [mul_le_mul_of_nonneg_left r pp.le]

/-- Control of the actual reference velocity at one prescribed label.
No pointwise spatial estimate of the angular defect is required. -/
theorem mismatch_zero {A : ℝ} (a : 0 < A) (v : p.defectSize s ≤ A) :
    ‖p.mismatch s 0‖ ≤ 14*A := by
  have pr := p.mismatch_primitive s
  have mean : coeff (fun y => p.mismatch s y-p.mismatch s 0) 0 = -p.mismatch s 0 := by
    rw [coeff_sub pr.cont continuous_const,constant_coeff,if_pos rfl,pr.zero,zero_sub]
  rw [←norm_neg,←mean]
  apply mean_cap
  intro y hy
  let g := fun u => p.defectField s u - p.closureRate s
  have c : Continuous g := (p.defect_cont s).sub continuous_const
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=y)
    (fun x _ => p.mismatch_slope s x) (c.intervalIntegrable ..)
  rw [←d]
  have f := (p.defect_cont s).norm
  have b : (∫ u in (0:ℝ)..y, ‖g u‖) ≤ (∫ u in (0:ℝ)..y, ‖p.defectField s u‖ + A) := by
    apply intervalIntegral.integral_mono_on hy.1 (c.norm.intervalIntegrable ..)
      ((f.add continuous_const).intervalIntegrable ..)
    intro x _
    exact (norm_sub_le ..).trans (add_le_add le_rfl ((p.closure_bound s).trans v))
  rw [intervalIntegral.integral_add (f.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at b
  have m := (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
    (Filter.Eventually.of_forall fun u => norm_nonneg (p.defectField s u))
    (f.intervalIntegrable 0 period)).trans (field_bound p s a v)
  have r : period ≤ 7 := by unfold period; linarith only [Real.pi_lt_d4]
  apply ((intervalIntegral.norm_integral_le_integral_norm hy.1).trans b).trans
  linarith only [m,mul_le_mul_of_nonneg_right r a.le,
    mul_le_mul_of_nonneg_right hy.2 a.le]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.field_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.mismatch_zero
