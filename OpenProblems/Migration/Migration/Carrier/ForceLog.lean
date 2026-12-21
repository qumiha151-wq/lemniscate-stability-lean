import Migration.Carrier.CurvatureLog

/-! # Exact elastic force as a cubic polynomial in the logarithmic velocity jet -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

def cubic (q a b : ℂ) :=
  b.im - 3*q.re*a.im - a.re*q.im + 2*q.re^2*q.im + q.im^3/2

theorem grad_rate {a b : ℂ} (d : ContDiff ℝ ∞ (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (u : HasDerivAt (logSlope (deriv γ)) a x) (v : HasDerivAt (deriv (logSlope (deriv γ))) b x) :
    let q := logSlope (deriv γ) x
    HasDerivAt (Flow.curvatureGradient γ)
      ((bendX q a b - 2*q.re*bend q a) / Flow.speed γ x ^ 2) x := by
  have h := speed_rate (d.differentiable (by simp) x) p₀
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  have m := (bend_rate u v).div (h.pow 2) (pow_ne_zero 2 l)
  apply (m.congr_of_eventuallyEq (f₁:=Flow.curvatureGradient γ) ?_).congr_deriv
  · simp only [u.deriv,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    field_simp
  filter_upwards [d.continuous.continuousAt.eventually_ne p₀] with y e
  exact grad d e

theorem force_cubic {q a b : ℂ} (d : ContDiff ℝ ∞ (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (w : logSlope (deriv γ) x = q) (u : HasDerivAt (logSlope (deriv γ)) a x)
    (v : HasDerivAt (deriv (logSlope (deriv γ))) b x) :
    Flow.speed γ x ^ 3 * Flow.force γ x = cubic q a b := by
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  rw [Flow.force,Flow.curvatureSecond,Flow.arcDerivative,(grad_rate d p₀ u v).deriv,
    curvature (d.differentiable (by simp) _) p₀,smul_eq_mul,w]
  unfold cubic bendX bend
  field_simp
  ring

theorem force (d : ContDiff ℝ ∞ (deriv γ)) (p₀ : deriv γ x ≠ 0) :
    let U := deriv γ
    let a := deriv U x
    let b := deriv (deriv U) x
    let c := deriv (deriv (deriv U)) x
    Flow.speed γ x ^ 3 * Flow.force γ x = cubic (a/U x) (first (U x) a b) (second (U x) a b c) :=
  force_cubic d p₀ rfl (log_first d p₀) (log_second d p₀)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.grad_rate
#print axioms MigrationGeometry.Carrier.Modulation.force_cubic
#print axioms MigrationGeometry.Carrier.Modulation.force
