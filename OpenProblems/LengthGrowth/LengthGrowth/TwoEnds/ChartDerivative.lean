import LengthGrowth.TwoEnds.SpatialDerivatives

/-! # All derivatives of the cutoff displacement and the first derivative of the inverse Jacobian -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem change_rule (i : ℕ) (l b s : ℝ) :
    HasDerivAt (change i l b) (change (i+1) l b s) s := by
  have j := contDiff_infty.mp (cutoff_smooth l) (i+1)
  rw [Nat.cast_add,Nat.cast_one] at j
  have e := (j.differentiable_iteratedDeriv' i s).hasDerivAt
  unfold change
  rw [iteratedDeriv_succ]
  exact e.const_mul (-b)

theorem jac_rule (l b s : ℝ) :
    HasDerivAt (jac l b) (change 2 l b s) s := (change_rule 1 l b s).const_add 1

theorem inverse_rule (h : jac l b s ≠ 0) :
    HasDerivAt (fun r => (jac l b r)⁻¹) (-change 2 l b s * (jac l b s)⁻¹^2) s := by
  apply ((jac_rule l b s).inv h).congr_deriv
  rw [inv_pow,div_eq_mul_inv]

theorem no_center_transport (a : Profile) (hl : 1 ≤ l) (b w r s : ℝ) :
    deriv (truncated a l) s * drift l w b r s = 0 := by
  by_cases v : s ≤ 11*l/20
  · rw [(origin (w := w) (r := r) hl b v).2.2,mul_zero]
  rw [← iteratedDeriv_one,flat_jet a hl (show l/5 < s by linarith) (by decide),zero_mul]

theorem fixed_profile (a : Profile) (hl : 1 ≤ l) (b s : ℝ) (i : ℕ) :
    (jac l b s)⁻¹ * iteratedDeriv (i+1) (truncated a l) s =
      iteratedDeriv (i+1) (truncated a l) s := by
  by_cases v : s ≤ 11*l/20
  · rw [(origin (w := 0) (r := 0) hl b v).2.1,inv_one,one_mul]
  rw [flat_jet a hl (show l/5 < s by linarith) (Nat.succ_pos _),mul_zero]

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.change_rule
#print axioms LengthGrowth.TwoEnds.Motion.Chart.inverse_rule
#print axioms LengthGrowth.TwoEnds.Motion.Chart.no_center_transport
#print axioms LengthGrowth.TwoEnds.Motion.Chart.fixed_profile
