import SolitonClassification.Ray.NormalObservation

/-! # The negative stress projection and its exact arclength derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

def drop (s : ℝ) := x.v s*x.F s - x.k s^2/2*x.G s

theorem ddrop (s : ℝ) : HasDerivAt x.drop (x.F s^2 - x.k s^2/2) s := by
  apply (((x.dv s).mul (x.dF s)).sub ((((x.dk s).pow 2).div_const 2).mul
    (x.dG s))).congr_deriv
  simp
  ring

theorem negative (s : ℝ) : x.drop s = -(x.S s * conj (x.X s)).re := by
  have t : x.T s * conj (x.T s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,x.norm_T]
    simp
  unfold drop S X
  rw [map_mul,mul_mul_mul_comm, t,mul_one]
  simp [sq]

theorem drop_bound (s : ℝ) : x.drop s ≤ ‖x.S s‖ * ‖x.X s‖ := by
  rw [x.negative]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (by simp))

theorem normX (s : ℝ) : ‖x.X s‖^2 = x.F s^2 + x.G s^2 := by
  rw [X,norm_mul,x.norm_T,mul_one,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

theorem normS (s : ℝ) : ‖x.S s‖^2 = (x.k s^2/2)^2 + x.v s^2 := by
  rw [S,norm_mul,x.norm_T,mul_one,Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

theorem components (s : ℝ) :
    |x.F s| ≤ ‖x.X s‖ ∧ |x.G s| ≤ ‖x.X s‖ ∧ x.k s^2/2 ≤ ‖x.S s‖ ∧ |x.v s| ≤ ‖x.S s‖ := by
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [x.normX s,norm_nonneg (x.X s),sq_abs (x.F s),sq_nonneg (x.G s)]
  · nlinarith only [x.normX s,norm_nonneg (x.X s),sq_abs (x.G s),sq_nonneg (x.F s)]
  · nlinarith only [x.normS s,norm_nonneg (x.S s),sq_nonneg (x.v s)]
  · nlinarith only [x.normS s,norm_nonneg (x.S s),sq_abs (x.v s),sq_nonneg (x.k s^2/2)]

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.negative
#print axioms ClosedSimilarity.Limits.Ray.Shot.ddrop
#print axioms ClosedSimilarity.Limits.Ray.Shot.components
