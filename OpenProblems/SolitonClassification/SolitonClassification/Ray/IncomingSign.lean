import SolitonClassification.Ray.StraightReturn

/-! # Emergence fixes the negative direction and the return parabola -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def waveHeight (t : ℝ) := (2*t-γ*t^2)/3
def endTime := 2/γ

theorem height_pos {t : ℝ} (i : t ∈ Ioo 0 endTime) : 0 < waveHeight t := by
  have j := (lt_div_iff₀ γ_pos).mp i.2
  unfold waveHeight
  linarith only [mul_lt_mul_of_pos_left j i.1]

theorem axis_repr {W : ℝ → ℂ} {t : ℝ} (p : 0 < ‖W t‖) :
    W t = axis W t * (‖W t‖:ℂ) := by
  rw [axis,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]

namespace Departure

variable {z : ℕ → Motion} {Y W : ℝ → ℂ} (h : Departure z Y W)
include h

variable {b : ℝ} (v : ∀ t ∈ Ioc 0 b, 0 < ‖W t‖)
include v

theorem incoming (p : 0 < b) : axis W b = -Y 0 ∧ ‖W b‖ = waveHeight b := by
  have i := v b ⟨p,le_rfl⟩
  let m : ℝ := 3*‖W b‖ + γ*b^2
  have j : 0 < m := by unfold m; have := γ_pos; positivity
  have d : (m:ℂ)*axis W b = -((2*b:ℝ):ℂ)*Y 0 := by
    unfold m
    push_cast
    linear_combination 3*h.polynomial v p - 3*axis_repr i
  have f := congrArg norm d
  rw [norm_mul,norm_mul,norm_neg,axis_unit i,h.unit,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos j,abs_of_pos (by positivity : 0 < 2*b),
    mul_one,mul_one] at f
  constructor
  · rw [f,neg_mul,← mul_neg] at d
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : 2*b ≠ 0)) d
  · unfold waveHeight
    unfold m at f
    linarith only [f]

theorem formula (p : 0 < b) :
    Y b = (↑(1-γ*b):ℂ)*Y 0 ∧ W b = -(waveHeight b:ℂ)*Y 0 := by
  obtain ⟨l,k⟩ := h.incoming v p
  constructor
  · rw [h.line v ⟨p,le_rfl⟩,l]
    push_cast
    ring
  · rw [axis_repr (v b ⟨p,le_rfl⟩),l,k]
    ring

end Departure

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Departure.incoming
#print axioms ClosedSimilarity.Limits.Ray.Departure.formula
