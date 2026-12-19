import SolitonClassification.Limits.PassageBending
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The quadratic phase cost is the area of a semicircle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem phase_arc (h : c∈centers Y W) :
    (∫ x in leftEnd W c..rightEnd W c, radius W x) =
      π/(2*omega0)*radius W c^2 := by
  let r := halfSpan W c
  have p : 0<r := positive h
  have k := intervalIntegral.integral_comp_mul_add (radius W)
    (a:=(-1:ℝ)) (b:=1) p.ne' c
  rw [show r*(-1)+c=leftEnd W c by unfold leftEnd r;ring,
    show r*1+c=rightEnd W c by unfold rightEnd r;ring,smul_eq_mul] at k
  have d : (∫ x in (-1:ℝ)..1, radius W (r*x+c)) = radius W c*(π/2) := by
    rw [←integral_sqrt_one_sub_sq,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x i
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at i
    have e : r*x+c∈Icc (leftEnd W c) (rightEnd W c) := by
      change c-r≤r*x+c ∧ r*x+c≤c+r
      constructor <;> nlinarith [i.1,i.2]
    have b : ‖W (r*x+c)‖=radius W c^2*(1-x^2) := by
      have m : radius W c=r*omega0 := (div_mul_cancel₀ _ omega0_pos.ne').symm
      rw [a.magnitude h e,m,←freq]
      dsimp only [r];ring
    change √‖W (r*x+c)‖=_
    rw [b,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (radius_pos h.2).le]
  rw [k,←div_eq_inv_mul,div_eq_iff p.ne'] at d
  rw [d]
  unfold r halfSpan
  ring

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.phase_arc
