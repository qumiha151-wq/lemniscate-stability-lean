import LengthGrowth.ActualFlow.NashDeficitCombination

noncomputable section
namespace LengthGrowth.NashConstants
open Real

/-- The allowed excess over the circular value at signed turning n. -/
def allowance (n : ℝ) : ℝ := 8*π+12*Real.sqrt (1+16*n^2)

theorem allowance_pos (n : ℝ) : 0 < allowance n := by
  unfold allowance
  positivity

theorem allowance_upper {n : ℝ} (hn : 1 ≤ n^2) :
    allowance n ≤ 2*(2*π*n)^2 := by
  have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
  have ub : π ≤ 13/4 := by linarith only [Real.pi_lt_d2]
  have s : Real.sqrt (1+16*n^2) ≤ (25/6)*n^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hn, sq_nonneg (n^2-1)]
  have p : 76*n^2 ≤ 2*(2*π*n)^2 := by
    have k : 76 ≤ 8*π^2 := by nlinarith only [lb, sq_nonneg (π-157/50)]
    nlinarith only [mul_le_mul_of_nonneg_right k (sq_nonneg n)]
  unfold allowance
  linarith only [s,hn,ub,p]

theorem allowance_one : 74 ≤ allowance 1 := by
  have s : (41/10:ℝ) ≤ Real.sqrt (1+16*(1:ℝ)^2) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  unfold allowance
  have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
  exact le_trans (show (74:ℝ) ≤ 8*(157/50)+12*(41/10) by norm_num)
    (add_le_add (mul_le_mul_of_nonneg_left lb (by norm_num))
      (mul_le_mul_of_nonneg_left s (by norm_num)))

theorem allowance_neg (n : ℝ) : allowance (-n) = allowance n := by
  simp only [allowance,neg_sq]

/-- The mass deficit supplies a uniform gain at every nonzero winding. -/
theorem no_rate_deficit {d q z n : ℝ} (hn : 1 ≤ n^2) (hz : 0≤z)
    (cap : d≤allowance n)
    (fourth : 2*(q+(61/50)*(2*π*n)^2)≤d*z)
    (nash : 3*z^2+4*π*z+3≤q) : False := by
  let r := Real.sqrt (1+16*n^2)
  have rs : r^2=1+16*n^2 := Real.sq_sqrt (by positivity)
  have k : 24 < (61/25)*π^2 := by
    have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
    nlinarith only [lb, sq_nonneg (π-157/50)]
  change d ≤ 8*π+12*r at cap
  nlinarith only [mul_lt_mul_of_pos_right k (show 0<n^2 by linarith only [hn]),
    fourth,nash,sq_nonneg (z-r),rs,mul_le_mul_of_nonneg_right cap hz]

end LengthGrowth.NashConstants
#print axioms LengthGrowth.NashConstants.no_rate_deficit
