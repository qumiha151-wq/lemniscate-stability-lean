import SolitonClassification.Reflection.IntegralOperator

/-! # A summable series of operator powers solves the linearized equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem invert_from_powers {A : E →L[ℝ] E} (h : Summable (fun n : ℕ => A^n)) :
    ContinuousLinearMap.IsInvertible (1-A) := by
  let B := ∑' n : ℕ, A^n
  have c : B=1+A*B := by
    have t := h.tsum_eq_zero_add
    simp only [pow_zero,pow_succ',h.tsum_mul_left] at t
    exact t
  have d : B=1+B*A := by
    have t := h.tsum_eq_zero_add
    simp only [pow_zero,pow_succ,h.tsum_mul_right] at t
    exact t
  have m : (1-A)*B=1 := by rw [sub_mul,one_mul,sub_eq_iff_eq_add];exact c
  have n : B*(1-A)=1 := by rw [mul_sub,mul_one,sub_eq_iff_eq_add];exact d
  let u : (E →L[ℝ] E)ˣ := ⟨1-A,B,m,n⟩
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u,rfl⟩

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.invert_from_powers
