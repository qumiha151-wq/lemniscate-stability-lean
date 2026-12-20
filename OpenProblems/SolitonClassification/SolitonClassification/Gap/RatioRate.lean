import SolitonClassification.Gap.RatioControl

/-! # A two-term derivative estimate for the signed ratio. -/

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

theorem product_err (t : ℝ) :
    s.rad t*s.err t*s.height t≤budget*s.ε/s.ν*s.height t^2 := by
  have p := s.νp
  have q := s.rp t
  rw [err,←s.eq]
  calc
    _ = budget*s.ε/s.rad t*s.height t^2 := by field_simp
    _ ≤ _ := by
      have := budget_pos
      have := s.ep
      gcongr
      exact s.low t

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem signed_rate (t : ℝ) :
    |s.vk t|≤410*|s.p.b|+2085*(budget*s.ε/s.ν)*s.height t^2 := by
  rw [Support.vk]
  apply (abs_sub _ _).trans
  linarith only [c.divided_mass t,c.divided_impulse t,s.product_err t]

theorem small_y {t : ℝ} (h : |s.key t|≤s.ν/8) : 32*s.Y t^2 ≤ s.sumSq t := by
  have i := pow_le_pow_left₀ (abs_nonneg _) (h.trans (div_le_div_of_nonneg_right
    (s.low t) (by norm_num : (0:ℝ)≤8))) 2
  rw [sq_abs,div_pow,s.eq] at i
  apply le_of_mul_le_mul_left _ (c.wp t)
  have q := mul_le_mul_of_nonneg_right i (one_pos.trans_le (s.sq_one t)).le
  rw [c.key_sq] at q
  linarith only [q,mul_le_mul_of_nonneg_right (c.w t).1 (one_pos.trans_le (s.sq_one t)).le]

theorem away_rate {t : ℝ} (h : |s.key t|≤s.ν/8) :
    s.sumSq t≤6*s.vx t := by
  have d := mul_le_mul_of_nonneg_right c.dilation γ_pos.le
  have i := (abs_le.mp (c.vx t)).1
  rw [meanX] at i
  have j := mul_le_mul (c.e t) (c.below t) (sq_nonneg _) (by norm_num)
  linarith only [i,j,d,c.small_y h,show s.sumSq t=3*γ+s.X t^2+s.Y t^2 from rfl,
    sq_nonneg (s.X t),sq_nonneg (s.Y t),γ_pos]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.signed_rate
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.away_rate
