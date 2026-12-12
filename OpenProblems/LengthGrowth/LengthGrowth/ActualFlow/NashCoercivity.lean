import LengthGrowth.ActualFlow.NashDeficitTurn

noncomputable section
namespace LengthGrowth.NashConstants
open Real

/-- Complete the square without assuming a sign on the time derivative. -/
theorem deficit_lower {d q z n : ℝ} (hz : 0 ≤ z) (cap : d ≤ allowance n)
    (nash : 3*z^2+4*π*z+3 ≤ q) :
    -(487/400)*(2*π*n)^2 ≤ q-d*z/2 := by
  let r := Real.sqrt (1+16*n^2)
  have rs : r^2=1+16*n^2 := Real.sq_sqrt (by positivity)
  have k : 48 ≤ (487/100)*π^2 := by
    have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
    nlinarith only [lb, sq_nonneg (π-157/50)]
  change d ≤ 8*π+12*r at cap
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg n),
    nash,sq_nonneg (z-r),rs,mul_le_mul_of_nonneg_right cap hz]

/-- The resulting quadratic in V/P is concave and positive on [0,2].
The error in the force projection thus controls the full variance. -/
theorem deficit_projection_gain {P V X Y : ℝ}
    (pp : 0 ≤ P) (vp : 0 < V) (cap : V ≤ 2*P)
    (lo : 3*P^2+513/100*P*V+V^2 ≤ X)
    (hi : X^2 ≤ (P+V)^3*(9*P+V)+16*(9*P+V)*Y) :
    P^2*V/1000 ≤ Y := by
  have h : 0 ≤ (26360:ℝ)*P^2+23009*P*V-17400*V^2 := by
    linarith only [mul_nonneg vp.le (sub_nonneg.mpr cap),
      mul_nonneg pp (sub_nonneg.mpr cap), sq_nonneg P]
  have sq := pow_le_pow_left₀ (by positivity) lo 2
  apply le_of_mul_le_mul_left (a:=16*(9*P+V)) _ (by positivity)
  linarith only [sq, hi, mul_nonneg (mul_nonneg pp vp.le) h]

end LengthGrowth.NashConstants
#print axioms LengthGrowth.NashConstants.deficit_projection_gain
