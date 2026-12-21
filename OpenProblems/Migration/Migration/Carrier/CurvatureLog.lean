import Migration.Carrier.LogarithmicJets

/-! # The curvature gradient and its spatial derivative in logarithmic coordinates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem im_deriv {z : ℂ} (h : HasDerivAt U z x) :
    HasDerivAt (fun y => (U y).im) z.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem re_deriv {z : ℂ} (h : HasDerivAt U z x) :
    HasDerivAt (fun y => (U y).re) z.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

def bend (q a : ℂ) := a.im - q.re * q.im
def bendX (q a b : ℂ) := b.im - (a.re * q.im + q.re * a.im)

theorem grad_deriv {a : ℂ} (d : ContDiff ℝ ∞ (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (u : HasDerivAt (logSlope (deriv γ)) a x) :
    HasDerivAt (Flow.curvature γ) (bend (logSlope (deriv γ) x) a / Flow.speed γ x) x := by
  have h := speed_rate (d.differentiable (by simp) x) p₀
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  have m := (im_deriv u).div h l
  apply (m.congr_of_eventuallyEq (f₁:=Flow.curvature γ) ?_).congr_deriv
  · unfold bend
    field_simp
  filter_upwards [d.continuous.continuousAt.eventually_ne p₀] with y e
  exact curvature (d.differentiable (by simp) y) e

theorem grad (d : ContDiff ℝ ∞ (deriv γ)) (p₀ : deriv γ x ≠ 0) :
    Flow.curvatureGradient γ x =
      bend (logSlope (deriv γ) x) (deriv (logSlope (deriv γ)) x) / Flow.speed γ x ^ 2 := by
  have q := log_first d p₀
  rw [Flow.curvatureGradient,Flow.arcDerivative,(grad_deriv d p₀ q).deriv,q.deriv,smul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

theorem bend_rate {a b : ℂ} (u : HasDerivAt U a x) (v : HasDerivAt (deriv U) b x) :
    HasDerivAt (fun s => bend (U s) (deriv U s)) (bendX (U x) a b) x := by
  apply ((im_deriv v).sub ((re_deriv u).mul (im_deriv u))).congr_deriv
  rfl

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.grad_deriv
#print axioms MigrationGeometry.Carrier.Modulation.grad
#print axioms MigrationGeometry.Carrier.Modulation.bend_rate
