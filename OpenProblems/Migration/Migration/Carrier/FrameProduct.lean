import Migration.Carrier.ForceLog

/-! # Exact logarithmic splitting of a modulated stationary tangent field -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

def axis (x : ℝ) := (x:ℂ)*Complex.I

theorem axis_rate {u : ℝ → ℝ} {w : ℝ} (d : HasDerivAt u w x) :
    HasDerivAt (fun y => axis (u y)) (axis w) x := d.ofReal_comp.mul_const _

theorem T_ne (x : ℝ) : T x ≠ 0 := norm_ne_zero_iff.mp (by rw [T_norm]; exact one_ne_zero)

theorem product_slope (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0) :
    logSlope (Z*T) =ᶠ[𝓝 x] (fun y => logSlope Z y + axis (k y)) := by
  filter_upwards [d.continuous.continuousAt.eventually_ne v] with y n
  dsimp only [logSlope,axis]
  rw [((d.differentiable (by simp) y).hasDerivAt.mul (T_d y)).deriv,Pi.mul_apply,N]
  field_simp [T_ne]

theorem product_first {a : ℂ} (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0)
    (h : HasDerivAt (logSlope Z) a x) :
    HasDerivAt (logSlope (Z*T)) (a + axis (p x)) x :=
  (h.add (axis_rate (k_d x))).congr_of_eventuallyEq (product_slope d v)

theorem product_second {b : ℂ} (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0)
    (h : HasDerivAt (deriv (logSlope Z)) b x) :
    HasDerivAt (deriv (logSlope (Z*T))) (b + axis (-(k x)^3/2)) x := by
  apply (h.add (axis_rate (p_d x))).congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.eventually_ne v] with y n
  rw [Pi.add_apply,(product_first d n (log_first d n)).deriv,(log_first d n).deriv]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.product_slope
#print axioms MigrationGeometry.Carrier.Modulation.product_first
#print axioms MigrationGeometry.Carrier.Modulation.product_second
