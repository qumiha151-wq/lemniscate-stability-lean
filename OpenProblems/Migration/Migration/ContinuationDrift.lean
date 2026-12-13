import Migration.ContinuationHorizon

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate

/-- Averaging this quantity yields the translational velocity without using
a pointwise estimate for the third spatial jet. -/
def drift (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((↑(integralStress f x - average (integralStress f)) : ℂ) +
    Complex.I * (↑(iteratedDeriv 1 f x) : ℂ)^3/2) * direction (f x)

private theorem direction_continuous {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    Continuous (fun x => direction (f x)) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sm.continuous).mul continuous_const)

theorem drift_cont {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) : Continuous (drift f) := by
  have ca := Complex.continuous_ofReal.comp
    ((integralStress_cont sm).sub (continuous_const (y:=average (integralStress f))))
  have cv := Complex.continuous_ofReal.comp (smooth_jet sm 1)
  exact (ca.add ((continuous_const.mul (cv.pow 3)).div_const 2)).mul (direction_continuous sm)

private theorem velocity_continuous {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    Continuous (velocity f) := by
  have v := smooth_jet sm 1
  have w := smooth_jet sm 2
  have n : Continuous (normalRate f) := ((smooth_jet sm 3).add ((v.pow 3).div_const 2)).neg
  have t : Continuous (tangentRate f) :=
    ((integralStress_cont sm).sub continuous_const).sub (v.mul w)
  have c := direction_continuous sm
  exact (t.smul c).add (n.smul (continuous_const.mul c))

private def driftFlux (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  (-(↑(iteratedDeriv 2 f x) : ℂ) * Complex.I - (↑(iteratedDeriv 1 f x) : ℂ)^2) *
    direction (f x)

private theorem driftFlux_deriv {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (driftFlux f) (velocity f x - drift f x) x := by
  have T := direction_rate (show HasDerivAt f (iteratedDeriv 1 f x) x by
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 x)
  have dv := (diff_jet sm 1 x).ofReal_comp
  have dw := (diff_jet sm 2 x).ofReal_comp
  apply (((dw.neg.mul_const Complex.I).sub (dv.pow 2)).mul T).congr_deriv
  simp only [velocity, tangentRate, normalRate, drift, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Nat.reduceAdd]
  linear_combination -((iteratedDeriv 2 f x : ℝ) : ℂ) * ((iteratedDeriv 1 f x : ℝ) : ℂ) *
    direction (f x) * Complex.I_mul_I

/-- The periodic boundary removes the total derivative in the mean velocity. -/
theorem integral_velocity_drift {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) :
    (∫ x in (0:ℝ)..period, velocity f x) = ∫ x in (0:ℝ)..period, drift f x := by
  have start : f period = f 0 := by simpa using per 0
  have seam : driftFlux f period = driftFlux f 0 := by simp only [driftFlux, jet_edge per, start]
  have v := velocity_continuous sm
  have d := drift_cont sm
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (v.intervalIntegrable ..) (d.intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => driftFlux_deriv sm x)
      ((v.sub d).intervalIntegrable ..), seam, sub_self]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.drift_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.integral_velocity_drift
