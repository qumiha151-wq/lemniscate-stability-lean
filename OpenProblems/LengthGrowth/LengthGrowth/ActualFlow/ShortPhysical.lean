import LengthGrowth.ActualFlow.ShortVelocity
noncomputable section
open scoped ComplexConjugate ContDiff
open FreeElasticScalar
namespace LengthGrowth.RotatingFront
open ActualFlow

namespace Profile
variable (a : Profile)

/-- A material label moves at minus the tangential speed in the logarithmic
time variable. Evaluating the geometric quantities in the regular chart
keeps the force independent of how the labels were obtained. -/
theorem moving_point (u : ℝ → ℝ) (du : ∀ τ, HasDerivAt u (-a.G (u τ)) τ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun z => a.turning z (u (clock z)))
      (-(force (a.turning t) (u (clock t))) • normal (a.turning t) (u (clock t))) t := by
  let s := u (clock t)
  have ds := (du (clock t)).comp t (clock_deriv ht)
  have dp := (a.place_deriv s).scomp t ds
  have hd := (a.factor_deriv ht).mul dp
  apply hd.congr_deriv
  have hp : (dilation t : ℂ) ≠ 0 := by exact_mod_cast (dilation_pos ht).ne'
  change (a.spin t / (dilation t:ℂ)^3 * (1/2 - (a.w:ℂ)*Complex.I)) * a.place s +
      a.factor t * ((-(a.G s)*(1/dilation t^4)) • a.direction s) =
      (-force (a.turning t) s) • normal (a.turning t) s
  rw [mul_assoc,a.place_eq,normal,a.turning_tangent ht,a.turning_force ht,
    factor,Complex.real_smul,Complex.real_smul]
  push_cast
  field_simp
  ring

theorem turning_second {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    curvatureSecond (a.turning t) s = (a.F s - a.k s^3/2) / dilation t^3 := by
  have h := a.turning_force ht s
  rw [force,a.turning_curvature ht,div_pow] at h
  linarith only [h,show (a.F s - a.k s^3/2) / dilation t^3 =
    a.F s / dilation t^3 - a.k s^3 / dilation t^3 / 2 by ring]

theorem turning_zeros {r t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0)) (s : ℝ) :
    (curvature (a.turning t) s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧
    (curvature (a.turning t) s = 0 → curvatureGradient (a.turning t) s ≠ 0) := by
  have e := (dilation_pos ht).ne'
  rw [a.turning_curvature ht,a.turning_gradient ht,div_eq_zero_iff,or_iff_left e]
  exact ⟨(h s).1,fun hz => div_ne_zero ((h s).2 hz) (pow_ne_zero _ e)⟩

end Profile

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Profile.moving_point
