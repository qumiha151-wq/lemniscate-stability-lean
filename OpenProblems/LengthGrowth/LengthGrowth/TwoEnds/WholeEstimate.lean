import LengthGrowth.TwoEnds.CenterMaps

/-! # One L2 and continuous-trace estimate uniform in time for the central field -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

variable (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

theorem traceMap_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t g, ‖traceMap c b t g‖ ≤ D * ‖g‖ := by
  let A := (‖c.Q‖ + (1+|η|)*‖c.P‖) * ‖oddData‖
  let B := (‖b.Q‖ + (1+|η|)*‖b.P‖) * ‖evenData‖
  refine ⟨‖combineLow‖ * max A B,by unfold A B; positivity,fun t g => ?_⟩
  change ‖combineLow (c.U t (oddData g), b.U t (evenData g))‖ ≤ _
  refine (combineLow.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg g)]
  apply max_le_max
  · unfold A
    rw [mul_assoc]
    exact ((c.U t).le_of_opNorm_le (c.bound t) _).trans
      (mul_le_mul_of_nonneg_left (oddData.le_opNorm g) (by positivity))
  · unfold B
    rw [mul_assoc]
    exact ((b.U t).le_of_opNorm_le (b.bound t) _).trans
      (mul_le_mul_of_nonneg_left (evenData.le_opNorm g) (by positivity))

theorem whole_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ g t, ‖spaceMap c b g‖ + ‖rateMap c b g‖ +
      ‖traceMap c b t g‖ ≤ C * ‖g‖ := by
  obtain ⟨D,d,h⟩ := traceMap_bound c b
  refine ⟨‖spaceMap c b‖ + ‖rateMap c b‖ + D + 1,by positivity,fun g t => ?_⟩
  rw [add_mul,add_mul,add_mul]
  exact (add_le_add (add_le_add ((spaceMap c b).le_opNorm g)
    ((rateMap c b).le_opNorm g)) (h t g)).trans (le_add_of_nonneg_right (by positivity))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.traceMap_bound
#print axioms LengthGrowth.TwoEnds.whole_bound
