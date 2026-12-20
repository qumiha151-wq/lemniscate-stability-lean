import SolitonClassification.Gap.OneSidedVariation

/-! # Integrable error bounds from the two scalar moment equations. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)

def tollJ := 12*budget*ceiling*separation s.p
def tollL := 16*ceiling*(|s.p.b|/s.ν)+81*budget*ceiling^2*separation s.p

theorem sep_pos : 0<separation s.p := div_pos s.ep (pow_pos s.νp _)
theorem tollJ_pos : 0<s.tollJ :=
  mul_pos (mul_pos (mul_pos (by norm_num) budget_pos) ceiling_pos) s.sep_pos

theorem tollL_pos : 0<s.tollL := by
  unfold tollL
  have := s.νp
  have := s.sep_pos
  have := budget_pos
  have := ceiling_pos
  positivity

theorem compareJ (t : ℝ) :
    12*budget*s.ε*s.height t^3≤ (s.tollJ*s.ν)*(s.ν*s.height t^2) := by
  have v := s.νp
  have q := s.hp t
  have w := s.ep
  have d := budget_pos
  rw [tollJ,show separation s.p=s.ε/s.ν^3 from rfl]
  field_simp
  linarith only [s.vh t]

theorem compareL (t : ℝ) :
    16*ceiling* |s.p.b|+81*budget*s.ε*s.height t^4 ≤ s.tollL*(s.ν*s.height t^2) := by
  have v := s.νp
  have q := s.hp t
  have w := s.ep
  have d := budget_pos
  have z := ceiling_pos
  rw [tollL,add_mul]
  apply add_le_add
  · rw [mul_assoc (16*ceiling)]
    have y : 1≤s.height t^2 := one_le_pow₀ (s.one_height t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←mul_assoc,div_mul_cancel₀ _ v.ne']
    exact le_mul_of_one_le_right (abs_nonneg _) y
  · rw [show separation s.p=s.ε/s.ν^3 from rfl]
    field_simp
    have h := pow_le_pow_left₀ (mul_pos v q).le (s.vh t) 2
    rw [mul_pow] at h
    linarith only [h]

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.compareL
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.compareJ
