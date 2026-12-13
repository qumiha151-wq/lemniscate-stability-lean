import Migration.ScalarFinal
import Migration.LaurentSlabEstimate

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem coeff_real_zero {f : ℝ → ℝ} (cf : Continuous f) :
    coeff (fun x => (f x : ℂ)) 0 = (average f : ℂ) := by
  have h := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := period)
    (cf.intervalIntegrable ..)
  simp only [Complex.ofRealCLM_apply] at h
  rw [Laurent.coeff_zero, Complex.real_smul, h, average, Complex.ofReal_div,
    Complex.ofReal_inv, div_eq_inv_mul]

private theorem integral_centered {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x in (0:ℝ)..period, f x - average f) = 0 := by
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, average,
    mul_div_cancel₀ _ period_pos.ne', sub_self]

/-- The real stress primitive in the angular velocity has precisely the
normalization used for the Laurent estimate. -/
private theorem stress_primitive {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    Laurent.MeanPrimitive (Laurent.stressInput (iteratedDeriv 1 f) (iteratedDeriv 2 f))
      (fun y => ((integralStress f y - average (integralStress f) : ℝ) : ℂ)) := by
  have cs := continuous_stress (sm.of_le (by decide))
  have ci := integralStress_cont sm
  change Laurent.MeanPrimitive (fun x => (AngleRecovery.stress f x : ℂ)) _
  constructor
  · simp only [integralStress, integral_centered cs, intervalIntegral.integral_same]
  · rw [coeff_real_zero (f := fun y => integralStress f y - average (integralStress f))
      (ci.sub continuous_const), average, integral_centered ci,
      zero_div, Complex.ofReal_zero]
  · intro y
    rw [coeff_real_zero cs, ← Complex.ofReal_sub]
    exact ((integralStress_deriv sm y).sub_const (average (integralStress f))).ofReal_comp

/-- Apply the closed projection estimate to the negative mismatch. The
two components of the elastic velocity then cancel inside the absolute value. -/
theorem projection_cost (p : AngularPiece) (s : ℝ) {G V W J : ℝ}
    (small : G ≤ 1/100) (cap : ‖centreDir p.f s‖ ≤ G)
    (hv : ∀ x ∈ Icc 0 period, |iteratedDeriv 1 (p.f s) x| ≤ V)
    (hw : ∀ x ∈ Icc 0 period, |iteratedDeriv 2 (p.f s) x| ≤ W)
    (hj : ∀ x ∈ Icc 0 period, |iteratedDeriv 3 (p.f s) x| ≤ J)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |inner ℝ (p.localVelocity s x) (rawNormal p.f s x) - rawForce p.f (fun _ => 1) s x| ≤
      ‖p.localVelocity s x + AngleRecovery.velocity (p.f s) x‖ + G*Laurent.shapeLoad V W J := by
  let Y := rawCurve p.f (fun _ => 1) (fun _ => 0) s
  have sm : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  have vel (y : ℝ) :
      HasDerivAt Y (((1:ℝ):ℂ)*(direction (p.f s y)-centreDir p.f s)) y :=
    (raw_properties p.sf contDiff_const contDiff_const p.pf).2.2.2.2 s y
  have no : normal Y x = rawNormal p.f s x := by
    rw [normal, Flow.tangent, arcDerivative, speed, (vel x).deriv, Complex.real_smul,
      Complex.ofReal_one, one_mul, rawNormal, mul_assoc]
  have fo : force Y x = rawForce p.f (fun _ => 1) s x :=
    label_force zero_lt_one ((cap.trans small).trans_lt (by norm_num)) sm vel x
  have turn (y : ℝ) : HasDerivAt (fun z => direction (p.f s z))
      (((iteratedDeriv 1 (p.f s) y : ℝ) : ℂ)*Complex.I*direction (p.f s y)) y := by
    apply direction_rate
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 y
  have b := Laurent.projected_normal_load (γ := Y) (T := fun y => direction (p.f s y))
    (ρ := 1) zero_lt_one (centreDir p.f s) (cap.trans small)
    (iteratedDeriv 1 (p.f s)) (iteratedDeriv 2 (p.f s)) (iteratedDeriv 3 (p.f s))
    (fun y => (vel y).deriv) (fun _ => ProjectedAngle.unit_direction _) turn
    (diff_jet sm 1) (diff_jet sm 2) hv hw hj (stress_primitive sm) hx
    (-(p.localVelocity s x + AngleRecovery.velocity (p.f s) x)) (h := 1) zero_le_one cap
  rw [norm_neg, one_mul G, fo, no] at b
  refine le_trans (le_of_eq ?_) b
  rw [← abs_neg (inner ℝ (p.localVelocity s x) (rawNormal p.f s x) - _)]
  congr 1
  simp only [AngleRecovery.velocity, tangentRate, normalRate, inner_neg_left, inner_add_left,
    real_inner_smul_left, Complex.ofReal_re]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.projection_cost
