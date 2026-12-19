import BernoulliFlow.TubeBending

/-! # A physical length bound from a last doubling -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

namespace Inside
variable {c} {s : ℝ} (a : Inside c s)
include a

theorem length (st : s≤t) :
    c.length t^4 ≤ 16*c.length s^4+100*tau^4*t := by
  have ht := a.start.trans st
  rcases le_or_gt (c.length t) (2*c.length s) with p|p
  · linarith only [pow_le_pow_left₀ (c.length_pos ht).le p 4,
      mul_nonneg (pow_nonneg tp.le 4) ht]
  obtain ⟨x,hx,i⟩ := intermediate_value_Icc st
    (c.length_continuousOn.mono (show Icc s t ⊆ Ici 0 from fun _ h => a.start.trans h.1))
    (show c.length t/2∈Icc (c.length s) (c.length t) from
      ⟨by linarith only [p],by linarith only [c.length_pos ht]⟩)
  have xp := a.start.trans hx.1
  have sec := c.secant_sq_le_energy_drop a.flow xp hx.2
  rw [show c.length t-c.length x=c.length x by linarith only [i]] at sec
  have v : c.length x^2 ≤ t*c.energy x^2 := by
    linarith only [sec,mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (c.energy t)),
      mul_nonneg xp (sq_nonneg (c.energy x))]
  have y : c.normalizedProduct x ≤ 2.5*tau^2 := by linarith only [a.bound hx.1]
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (c.normalizedProduct_nonneg x) y 2) ht
  unfold normalizedProduct at w
  have r : c.length x^4 ≤ t*(2.5*tau^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (c.length x)),w]
  rw [i] at r
  linarith only [r,show 0 ≤ (c.length s)^4 by positivity]

theorem envelope (st : s≤t) : rad c t^4 ≤ 16*rad c s^4+100*t := by
  rw [rad_eq c a.start,rad_eq c (a.start.trans st),div_pow,div_pow,
    div_le_iff₀ (pow_pos tp _),add_mul,mul_assoc,div_mul_cancel₀ _ (pow_pos tp 4).ne']
  linarith only [a.length st]

theorem quarter (st : s≤t) :
    c.length t ≤ (16*c.length s^4+100*tau^4*t)^((1:ℝ)/4) := by
  simpa only [←Real.rpow_natCast_mul (c.length_pos (a.start.trans st)).le,
    show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one] using
    (Real.rpow_le_rpow (show 0≤c.length t^4 by positivity) (a.length st) (show (0:ℝ)≤1/4 by norm_num))
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.length
#print axioms BernoulliFlow.Evolution.Inside.envelope
#print axioms BernoulliFlow.Evolution.Inside.quarter
