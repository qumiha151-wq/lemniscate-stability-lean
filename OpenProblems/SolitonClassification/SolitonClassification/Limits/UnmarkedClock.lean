import SolitonClassification.Limits.AngleClock

/-! # The harmonic clock on a translated limit without a marked maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem clock_global (h : ∀ t, 0<‖W t‖) (t : ℝ) :
    HasDerivAt (angleFrom W 0) (angular W t) t := by
  have c : Continuous (angular W) := continuous_const.div
    (continuous_of_focus a.stress).norm.sqrt (fun t => (radius_pos (h t)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem unmarked_formula (h : ∀ t, 0<‖W t‖) (t : ℝ) :
    companion W t=companion W 0*cos (angleFrom W 0 t)-Y 0*sin (angleFrom W 0 t) := by
  let f (x : ℝ) := angleFrom W 0 t-angleFrom W 0 x
  let g (x : ℝ) := companion W x*cos (f x)-Y x*sin (f x)
  have d (x : ℝ) : HasDerivAt g 0 x := by
    have e : HasDerivAt f (-angular W x) x :=
      (a.clock_global h x).const_sub _
    apply (((a.companion_d (h x)).mul e.cos.ofReal_comp).sub
      ((a.position_d (h x)).mul e.sin.ofReal_comp)).congr_deriv
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have i := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) t 0
  simpa only [g,f,sub_self,angle_self,sub_zero,cos_zero,sin_zero,Complex.ofReal_one,
    Complex.ofReal_zero,mul_one,mul_zero] using i

theorem angle_range {δ : ℝ} (d : 0<δ) (h : ∀ x, δ≤‖W x‖) (k : ∀ x, ‖W x‖≤1)
    {t : ℝ} (l : 0≤t) :
    omega0*t ≤ angleFrom W 0 t ∧ angleFrom W 0 t≤omega0/√δ*t := by
  have r (x : ℝ) := d.trans_le (h x)
  have m := a.clock_global r
  have v : Differentiable ℝ (angleFrom W 0) := fun x => (m x).differentiableAt
  have b (x : ℝ) : omega0≤deriv (angleFrom W 0) x := by
    rw [(m x).deriv]
    exact le_div_self omega0_pos.le (radius_pos (r x)) (Real.sqrt_le_one.mpr (k x))
  have c (x : ℝ) : deriv (angleFrom W 0) x≤omega0/√δ := by
    rw [(m x).deriv,angular]
    exact div_le_div_of_nonneg_left omega0_pos.le (Real.sqrt_pos.mpr d) (Real.sqrt_le_sqrt (h x))
  simpa only [angle_self,sub_zero] using And.intro
    (mul_sub_le_image_sub_of_le_deriv v b l) (image_sub_le_mul_sub_of_deriv_le v c l)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.unmarked_formula
#print axioms ClosedSimilarity.Limits.Convergence.angle_range
