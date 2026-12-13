import Migration.FluxProjection
import Migration.FluxSplit

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem mass_density_cont (p : AngularPiece) (s : ℝ) (hg : ‖centreDir p.f s‖ < 1) :
    Continuous (fun x =>
      (inner ℝ (p.localVelocity s x) (rawNormal p.f s x) - rawForce p.f (fun _ => 1) s x)^2 *
        ‖direction (p.f s x) - centreDir p.f s‖) := by
  let Y := rawCurve p.f (fun _ => 1) (fun _ => 0) s
  have sm : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  have raw := raw_properties (ρ := fun _ => 1) (b := fun _ => 0)
    p.sf contDiff_const contDiff_const p.pf
  have sy : ContDiff ℝ ∞ Y := raw.2.1.comp (contDiff_const.prodMk contDiff_id)
  have vel (x : ℝ) :
      HasDerivAt Y (((1:ℝ):ℂ)*(direction (p.f s x)-centreDir p.f s)) x :=
    raw.2.2.2.2 s x
  have reg (x : ℝ) : deriv Y x ≠ 0 := by
    rw [(vel x).deriv, Complex.ofReal_one, one_mul]
    exact norm_pos_iff.mp (factor_pos hg _)
  have no : rawNormal p.f s = normal Y := by
    funext x
    rw [normal, Flow.tangent, arcDerivative, speed, (vel x).deriv, Complex.real_smul,
      Complex.ofReal_one, one_mul, rawNormal, mul_assoc]
  have fo : rawForce p.f (fun _ => 1) s = force Y :=
    funext fun x => (label_force zero_lt_one hg sm vel x).symm
  have ct : Continuous (fun x => direction (p.f s x)) :=
    ((Complex.continuous_ofReal.comp sm.continuous).mul continuous_const).cexp
  have ce : Continuous (AngleRecovery.velocity (p.f s)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (velocity_spatial_derivative (sm.of_le (by decide)) x).continuousAt
  have cl : Continuous (p.localVelocity s) := by
    have h := (p.mismatch_primitive s).cont.sub ce
    simpa only [show p.mismatch s = p.localVelocity s + AngleRecovery.velocity (p.f s)
      from rfl, add_sub_cancel_right] using h
  rw [no, fo]
  exact (((cl.inner (normal_smooth sy reg).continuous).sub
    (force_smooth sy reg).continuous).pow 2).mul (ct.sub continuous_const).norm

/-- The projection cost is additive in the spatial RMS. The remaining
factor is the upper bound for the projected arclength density. -/
theorem mass_slice (p : AngularPiece) (s : ℝ) {G V W J : ℝ}
    (small : G ≤ 1/100) (cap : ‖centreDir p.f s‖ ≤ G)
    (hv : ∀ x ∈ Icc 0 period, |iteratedDeriv 1 (p.f s) x| ≤ V)
    (hw : ∀ x ∈ Icc 0 period, |iteratedDeriv 2 (p.f s) x| ≤ W)
    (hj : ∀ x ∈ Icc 0 period, |iteratedDeriv 3 (p.f s) x| ≤ J) :
    p.localMass s ≤ (1+G) * (period * (p.defectSize s + G * Laurent.shapeLoad V W J)^2) := by
  have ng := (norm_nonneg _).trans cap
  have nv := (abs_nonneg _).trans (hv 0 ⟨le_rfl,period_pos.le⟩)
  have nw := (abs_nonneg _).trans (hw 0 ⟨le_rfl,period_pos.le⟩)
  have nj := (abs_nonneg _).trans (hj 0 ⟨le_rfl,period_pos.le⟩)
  have cost : 0 ≤ G * Laurent.shapeLoad V W J := by unfold Laurent.shapeLoad; positivity
  have energy : Laurent.circleEnergy (p.mismatch s) ≤ p.defectSize s ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (p.split_energy s)
  have cm := (p.mismatch_primitive s).cont
  have env := Laurent.load_envelope cm (show 0 ≤ p.defectSize s from Real.sqrt_nonneg _)
    cost energy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left env (by positivity : 0 ≤ 1+G))
  rw [localMass, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on period_pos.le
    ((mass_density_cont p s ((cap.trans small).trans_lt (by norm_num))).intervalIntegrable ..)
    ((continuous_const.mul ((cm.norm.add continuous_const).pow 2)).intervalIntegrable ..)
  intro x hx
  have b := pow_le_pow_left₀ (abs_nonneg _) (p.projection_cost s small cap hv hw hj x hx) 2
  rw [sq_abs] at b
  have fac : ‖direction (p.f s x) - centreDir p.f s‖ ≤ 1+G := by
    refine (norm_sub_le ..).trans ?_
    rw [ProjectedAngle.unit_direction]
    exact add_le_add_right cap _
  exact (mul_le_mul b fac (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm ..)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mass_slice
