import SolitonClassification.FrozenCancellation

namespace ClosedSimilarity.FrozenStress.Orbit

/-- At the opposite tangent, the first half-turn bounds place the corrected
transverse coordinate above its forward comparison barrier. -/
theorem q0_at_opposite (z : Orbit) (s : ℝ) (big : 4/3 ≤ z.h s) (cap : z.h s ≤ 1.64)
    (bb : z.B s ≤ -0.6) (f : z.f s = 0) (g : z.g s = -1) (k : 0 ≤ z.k s) :
    0.5 ≤ z.q0 s := by
  have hp : 0 < z.h s := by linarith only [big]
  have hp0 : z.p s = 0 := neg_eq_zero.mp f
  have hq : z.q s = -1 := g
  have eq : z.h s = z.k s ^ 2 / 2 := by
    rw [Orbit.h, radial, hp0, hq]
    ring
  have kb : 1 ≤ z.k s := by nlinarith only [big,eq,k]
  have term : z.k s * z.g s / (3 * z.h s) ≤ -0.2 := by
    rw [g]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [cap,kb])
  have dd : z.D s ≤ 0 := by rw [Orbit.D,f]; norm_num
  have low : 0.8 ≤ -z.L s := by
    rw [Orbit.L]
    linarith only [bb,term,div_nonpos_of_nonpos_of_nonneg dd
      (show 0 ≤ 9 * z.h s ^ 2 by positivity)]
  have pp : z.P s ≤ 0 := by
    rw [Orbit.P,f]
    linarith only [sq_nonneg (z.B s)]
  have ee : 1 ≤ Real.exp (-z.P s / (6 * z.h s ^ 2)) :=
    Real.one_le_exp_iff.mpr (div_nonneg (neg_nonneg.mpr pp) (by positivity))
  have root : Real.sqrt (z.h s) ≤ 1.6 := by
    nlinarith only [Real.sq_sqrt hp.le,cap]
  have wt : 0.625 ≤ z.cancelWeight s :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr (by linarith only [ee,root])
  calc
    (0.5 : ℝ) = 0.8 * 0.625 := by norm_num
    _ ≤ z.q0 s := mul_le_mul low wt (by norm_num) (by linarith only [low])

end ClosedSimilarity.FrozenStress.Orbit

#print axioms ClosedSimilarity.FrozenStress.Orbit.q0_at_opposite
