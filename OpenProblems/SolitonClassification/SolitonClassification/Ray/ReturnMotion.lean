import SolitonClassification.Ray.TransitionExists
import SolitonClassification.Limits.SlowCompact
import SolitonClassification.Limits.AngularMomentum

/-! # Physical change of variables for the returning arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- A family member with the radial data already enforced. -/
structure Run (L q c : ℝ) where
  x : Shot
  R : ℝ
  passage : Turn x L R q c
  small : ∀ s ∈ Icc 0 (R^3), |x.θ s| ≤ 31*q

namespace Run

variable {L q c : ℝ} (z : Run L q c)

def time (t : ℝ) := z.R^3*(1+t)
def β := z.x.bearing z.R

theorem dt (t : ℝ) : HasDerivAt z.time (z.R^3) t := by
  apply (((hasDerivAt_id' t).const_add 1).const_mul (z.R^3)).congr_deriv
  simp

theorem pos : 0 < z.R := z.passage.pos

theorem nc : (z.R:ℂ) ≠ 0 := by exact_mod_cast z.pos.ne'

theorem project (t : ℝ) :
    ((z.x.F (z.time t)/z.R^3:ℝ):ℂ)*Complex.I*z.x.T (z.time t) =
      (z.x.T (z.time t)^2 * conj (1*z.x.path z.R (1+t)) - 1*z.x.path z.R (1+t))/2 := by
  let s := z.time t
  have h : z.x.T s * conj (z.x.T s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,z.x.norm_T]; simp
  change ((z.x.F s/z.R^3:ℝ):ℂ)*_ * z.x.T s =
    (z.x.T s^2*conj (1*(z.x.X s/(z.R:ℂ)^3)) - 1*(z.x.X s/(z.R:ℂ)^3))/2
  have a := z.nc
  simp only [one_mul,Shot.X,map_div₀,map_pow,map_mul,map_sub,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  linear_combination -(z.x.T s)*((z.x.G s:ℂ)+z.x.F s*Complex.I)*h

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.project
