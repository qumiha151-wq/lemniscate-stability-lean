import SolitonClassification.ZeroTurnScalarPolynomial

noncomputable section
open Real
namespace ClosedSimilarity.HalfShift

/-- Scalar inputs from the closure, Parseval and signed-area estimates.
P, W and m are norms. The two coefficients of p are in absolute value.
J is the absolute reference correlation with p. The force and area
moments are oriented by the sign of that correlation. -/
structure FrequencyData where
  P : ℝ
  W : ℝ
  m : ℝ
  sine : ℝ
  cosine : ℝ
  tail : ℝ
  J : ℝ
  forceMean : ℝ
  areaMean : ℝ
  rate : ℝ
  wp : 0 ≤ W
  mp : 0 ≤ m
  sp : 0 ≤ sine
  cp : 0 ≤ cosine
  rp : 0 < rate
  split : P^2 = sine^2 + cosine^2 + W^2
  remaining : cosine^2 + tail^2 = P^2
  angle : 16*π^2*m^2 ≤ 4*(sine^2 + cosine^2) + W^2
  closure : 0.563*sine ≤ 0.064*W + 0.071*(2*π*m)
  potential : 3*21.5*J - 14.82*P ≤ forceMean
  correlation : 0.563*cosine - 0.128*tail ≤ J
  signedArea : areaMean ≤ 0.006*tail + 0.0029*P + 0.106*m - 200*J/2156
  meanEquation : forceMean = rate * areaMean

namespace FrequencyData
variable (A : FrequencyData)

theorem sine_bound (pp : 0 < A.P) : A.sine < 0.183*A.P := by
  let n := 2*π*A.m
  have angle : 0.75*A.W^2 + n^2 ≤ A.P^2 := by
    dsimp only [n]
    linarith only [A.angle,A.split]
  have cs : (0.064*A.W + 0.071*n)^2 ≤
      (0.064^2/0.75+0.071^2) * (0.75*A.W^2+n^2) := by
    linarith only [sq_nonneg (0.064*n-0.75*0.071*A.W)]
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) A.sp) A.closure 2
  change (0.563*A.sine)^2 ≤ (0.064*A.W+0.071*n)^2 at sq
  by_contra! bad
  linarith only [sq,cs,angle,sq_pos_of_pos pp,pow_le_pow_left₀ (by positivity) bad 2]

private theorem angle_bound (pp : 0 < A.P) (big : 0.592*A.P ≤ A.cosine) :
    A.m ≤ 0.117*A.P + 0.16*(A.cosine-0.592*A.P) := by
  have s := pow_le_pow_left₀ A.sp (A.sine_bound pp).le 2
  have small := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2)
    (sq_nonneg A.m)
  have u := sub_nonneg.mpr big
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [A.angle,A.split,s,small,sq_nonneg (A.cosine-0.592*A.P),
    mul_nonneg pp.le u,sq_nonneg A.P]

theorem cosine_bound (pp : 0 < A.P) : A.cosine < 0.592*A.P := by
  by_contra! big
  have rem : A.tail ≤ 0.806*A.P := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [A.remaining,pow_le_pow_left₀ (by positivity) big 2,sq_nonneg A.P]
  have first : 0.230*A.P < A.J := by linarith only [rem,A.correlation,big,pp]
  have positive : 0 < A.forceMean := by linarith only [A.potential,first,pp]
  have negative : A.areaMean < 0 := by
    linarith only [A.signedArea,A.correlation,rem,A.angle_bound pp big,big,pp]
  rw [A.meanEquation] at positive
  exact (mul_neg_of_pos_of_neg A.rp negative).not_ge positive.le

theorem norm_bounds (pp : 0 < A.P) :
    0 < A.W ∧ A.sine^2 + A.cosine^2 ≤ (0.79*A.W)^2 ∧
    A.P ≤ 1.275*A.W ∧ A.m ≤ 0.150*A.W := by
  have s := pow_le_pow_left₀ A.sp (A.sine_bound pp).le 2
  have c := pow_le_pow_left₀ A.cp (A.cosine_bound pp).le 2
  have a : A.sine^2 + A.cosine^2 ≤ (0.79*A.W)^2 := by
    linarith only [s,c,A.split,sq_nonneg A.P]
  have p : A.P ≤ 1.275*A.W := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) A.wp)
    linarith only [a,A.split,sq_nonneg A.W]
  refine ⟨by linarith only [pp,p],a,p,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) A.wp)
  have small := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2)
    (sq_nonneg A.m)
  linarith only [a,A.angle,small,sq_nonneg A.W]

end FrequencyData
end ClosedSimilarity.HalfShift
#print axioms ClosedSimilarity.HalfShift.FrequencyData.norm_bounds
