import LengthGrowth.Inflections.Separator

/-! # A simultaneous positive lower bound on the finite profile arc -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

theorem weight_estimate (t : ℝ) :
    1/2 ≤ draw alpha t * draw Data.core.p t + draw beta t * draw Data.core.k t := by
  have r := (((alpha_light.signal t).mul (Data.sound.core.2.1.signal t)).add
    ((beta_light.signal t).mul (Data.sound.core.1.signal t))).sub
    ((Q_mark t).mul (Q_mark t))
  have d : (digit high (width+width) defect : ℝ) ≤ ((grid : ℝ)^2/10000)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h : (digit high (width+width) defect : ℝ) * 10^8 ≤ (grid:ℝ)^4 := by
      exact_mod_cast separation_check
    norm_num at h ⊢
    linarith only [h]
  have h := r.small high_ok (by decide) (by decide +kernel) (phase_norm _)
    (by positivity) d
  have g : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  have i : (2 * ((width+width:ℕ):ℝ) + 1) ≤ 5000 := by norm_num [width]
  have j := (abs_le.mp (h.trans
    (mul_le_mul_of_nonneg_right i (by positivity)))).1
  apply le_of_mul_le_mul_left _ (pow_pos g 2)
  linarith only [j]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.weight_estimate
