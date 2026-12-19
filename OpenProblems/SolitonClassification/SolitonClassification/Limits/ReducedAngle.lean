import SolitonClassification.Limits.ConverseAngle

/-! # Reduce the rotation fraction without changing the real angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem reduce_angle {n : ℕ} {t : ℝ} {m : ℤ}
    (i : 0<n) (a : n*t=m*(2*π)) :
    ∃ q : ℚ, t=q*(2*π) ∧ q.den*t=q.num*(2*π) ∧ (q.den∣n) := by
  let q := (m:ℚ)/n
  have b : t=(q:ℝ)*(2*π) := by
    have w : (n:ℝ)≠0 := by positivity
    unfold q
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff w,mul_comm]
    exact a
  have h := q.den_pos
  have j : (q.den:ℝ)*t=q.num*(2*π) := by
    rw [b,Rat.cast_def,←mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have d : (q.num:ℝ)*n=(q.den:ℝ)*m := by
    apply mul_right_cancel₀ (show (2*π:ℝ)≠0 by positivity)
    linear_combination (q.den:ℝ)*a-(n:ℝ)*j
  refine ⟨q,b,j,Int.natCast_dvd_natCast.mp (q.isCoprime_num_den.symm.dvd_of_dvd_mul_left ?_)⟩
  exact ⟨m,by exact_mod_cast d⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.reduce_angle
