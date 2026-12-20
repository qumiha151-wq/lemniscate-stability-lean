import SolitonClassification.Limits.EllipseConstants

/-! # Differentiate the proposed angle function and its axis-ratio coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def variableRate (t : ℝ) := (t^4-1)/(2*t^3)
def tilt (t : ℝ) := 2*slope*ellipseVariable t+slope-offset

theorem variable_d {t : ℝ} (u : 0<t) :
    HasDerivAt ellipseVariable (variableRate t) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_sub 1).pow 2).div
    (((hasDerivAt_id' t).pow 2).const_mul 4) (by change 4*t^2≠0;positivity)).congr_deriv
  rw [variableRate]
  norm_num
  field_simp
  ring

theorem rate_negative {t : ℝ} (u : t∈Ioo (0:ℝ) 1) : variableRate t<0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_one₀ u.1.le u.2 (by decide)))
    (mul_pos two_pos (pow_pos u.1 _))

theorem Q_at_d {t : ℝ} (u : 0<t) :
    HasDerivAt (fun y => Q (ellipseVariable y)) (slope*variableRate t) t :=
  ((variable_d u).const_mul slope).const_add _

theorem angle_d {t : ℝ} (u : 0<t) :
    HasDerivAt angle (K*variableRate t*tilt t) t := by
  apply ((((variable_d u).const_add 1).const_mul K).mul (Q_at_d u)).congr_deriv
  simp only [Q,tilt];ring

theorem target_simple : angle target=0 ∧ deriv angle target<0 := by
  have v := slope_pos
  have w := offset_pos
  have t : 0<tilt target := by
    have e := target_eq
    unfold Q at e
    rw [tilt];linarith only [v,w,e]
  rw [angle, target_eq,mul_zero,(angle_d target_bounds.1).deriv]
  exact ⟨rfl,mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg K_pos (rate_negative target_bounds)) t⟩

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.variable_d
#print axioms ClosedSimilarity.Limits.Selected.angle_d
#print axioms ClosedSimilarity.Limits.Selected.target_simple
