import SolitonClassification.Ray.GrowthBounds

/-! # A single quadratic weight for position, stress and their derivatives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def denom (t : ℝ) := 1+t^2
def state (z : Motion) (t : ℝ) := (z.Y t,z.W t)
def field (z : Motion) (t : ℝ) := (z.T t,(z.F t:ℂ)*Complex.I*z.T t)
def packed (z : Motion) (t : ℝ) := (denom t)⁻¹ • state z t
def velocity (z : Motion) (t : ℝ) :=
  (denom t)⁻¹ • field z t + (-(2*t)/denom t^2) • state z t

theorem denom_pos (t : ℝ) : 0 < denom t := by unfold denom; positivity
theorem denom_abs (t : ℝ) : 2*|t| ≤ denom t := by
  unfold denom
  linarith only [sq_nonneg (|t|-1),sq_abs t]

theorem packed_d (z : Motion) (t : ℝ) : HasDerivAt (packed z) (velocity z t) t := by
  have h : HasDerivAt denom (2*t) t := by
    apply (((hasDerivAt_id' t).pow 2).const_add 1).congr_deriv
    simp
  exact (h.inv (denom_pos t).ne').smul ((z.dY t).prodMk (z.W_d t))

namespace Origin

variable {z : Motion} (p : Origin z)
include p

theorem state_bound (t : ℝ) : ‖state z t‖ ≤ 3*denom t := by
  rw [state,Prod.norm_def]
  have h := denom_abs t
  unfold denom at *
  apply max_le
  · linarith only [h,p.point_bound t,sq_nonneg t]
  · linarith only [h,p.stress_bound t,sq_abs t,sq_nonneg t]

theorem field_bound (t : ℝ) : ‖field z t‖ ≤ 3*denom t := by
  simp only [field,Prod.norm_def,z.unit,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,mul_one]
  have h := denom_abs t
  unfold denom at *
  exact max_le (by linarith only [sq_nonneg t])
    (by linarith only [h,p.force_bound t,sq_nonneg t])

end Origin

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.packed_d
#print axioms ClosedSimilarity.Limits.Ray.Origin.state_bound
#print axioms ClosedSimilarity.Limits.Ray.Origin.field_bound
