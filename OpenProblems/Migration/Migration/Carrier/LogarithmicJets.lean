import Migration.Carrier.VelocityAngle

/-! # Two logarithmic derivatives expressed by the velocity jet at a single point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem smooth_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (d : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp d).2

def first (z a b : ℂ) := b/z - (a/z)^2
def second (z a b c : ℂ) := c/z - 3*(a/z)*(b/z) + 2*(a/z)^3

theorem log_first (d : ContDiff ℝ ∞ U) (p : U x ≠ 0) :
    HasDerivAt (logSlope U) (first (U x) (deriv U x) (deriv (deriv U) x)) x := by
  apply (((smooth_deriv d).differentiable (by simp) x).hasDerivAt.div
    (d.differentiable (by simp) x).hasDerivAt p).congr_deriv
  unfold first
  field_simp

theorem log_second (d : ContDiff ℝ ∞ U) (p : U x ≠ 0) :
    HasDerivAt (deriv (logSlope U)) (second (U x) (deriv U x) (deriv (deriv U) x)
      (deriv (deriv (deriv U)) x)) x := by
  have a := ((smooth_deriv (smooth_deriv d)).differentiable (by simp) x).hasDerivAt.div
    (d.differentiable (by simp) x).hasDerivAt p
  have b := a.sub ((log_first d p).pow 2)
  apply (b.congr_of_eventuallyEq (f₁:=deriv (logSlope U)) ?_).congr_deriv
  · simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,first,second,logSlope]
    field_simp
    ring
  filter_upwards [d.continuous.continuousAt.eventually_ne p] with y e
  exact (log_first d e).deriv

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.log_first
#print axioms MigrationGeometry.Carrier.Modulation.log_second
