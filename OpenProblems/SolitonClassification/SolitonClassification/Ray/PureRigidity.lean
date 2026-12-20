import SolitonClassification.Ray.SupportScaling

/-! # The inhomogeneous support equation fixes the scale on any nonstraight arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace RateChange

variable {x y : Shot} {r s ε : ℝ} (h : RateChange x y r s ε)
include h

theorem rigid {t : ℝ} (v : y.k t ≠ 0) : r^2 = 1 := by
  have e : y.G =ᶠ[𝓝 t] fun a => r^3*x.G (s+r*a) := by
    filter_upwards [(y.dk t).continuousAt.eventually_ne v] with a i
    exact h.support i
  have u : HasDerivAt (fun t => s+r*t) r t := by simpa using
    (((hasDerivAt_id' t).const_mul r).const_add s)
  have d := (y.dG t).unique ((((x.dG _).comp t u).const_mul (r^3)).congr_of_eventuallyEq e)
  have m : y.k t*y.F t = r^4*(x.k (s+r*t)*x.F (s+r*t)) := by
    rw [h.shape,h.force]
    linear_combination r^4*x.k (s+r*t)*x.F (s+r*t) * h.signed
  have j : r^4 = 1 := by linarith only [m,d]
  exact (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp (by rw [← pow_mul,one_pow];exact j)

end RateChange

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.RateChange.rigid
