import Migration.Carrier.SlowTest

/-! # The physical translation projection of the differential for every smooth slow test -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y U : ℝ → ℝ → ℂ} {e s t a x τ : ℝ}

def linearized (Y U : ℝ → ℝ → ℂ) (t a : ℝ) :=
  linearPhase (da Y t a) (da (da Y) t a) (da U t a) (da (da U) t a) (dt U t a)

def projectedTest (Y U : ℝ → ℝ → ℂ) (e t a x : ℝ) :=
  deriv (fun s => e * principal (vary Y U e s) t a x) 0

variable (d : ∀ b, ContDiffAt ℝ ∞ (Function.uncurry Y) (t,b))
    (f : ∀ b, ContDiffAt ℝ ∞ (Function.uncurry U) (t,b))
    (u : da Y t a ≠ 0) (p : dt Y t a = phaseRate (da Y t a) (da (da Y) t a))
include d f u p

theorem test_point (e : ℝ) :
    projectedTest Y U e t a =
      translation e (da Y t a) (da (da Y) t a) (da U t a) (da (da U) t a) (dt U t a) := by
  funext x
  let c : ℂ := (e/drift:ℝ)
  have j := head_d (path_d (da Y t a) (c*da U t a) 0)
    (path_d (da (da Y) t a) (c*da (da U) t a) 0)
    (path_d (dt Y t a) (c*dt U t a) 0)
    (by rwa [path_zero]) (by simpa only [path_zero] using p) x
  simp only [path_zero] at j
  simp only [projectedTest,principal,vary_aa (smooth_slice d) (smooth_slice f),
    vary_a (smooth_slice d) (smooth_slice f),vary_t (d a) (f a)]
  exact (j.const_mul e).deriv

theorem test_mean (e : ℝ) :
    meanN (projectedTest Y U e t a) =
      ((clockFactor*e^2:ℝ):ℂ)*mass (linearized Y U t a / da Y t a) := by
  rw [test_point d f u p,translation_mean]
  rfl

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.test_point
#print axioms MigrationGeometry.Carrier.Modulation.test_mean
