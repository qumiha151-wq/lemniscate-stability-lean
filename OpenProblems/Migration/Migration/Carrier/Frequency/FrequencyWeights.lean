import Migration.Carrier.Frequency.FourthGap

/-! # Polynomial weights and distance to the radial frequency shell -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}

def wt (n : ℤ) := 1 + |(n:ℝ)|
def freq (ξ : ℝ) (n : ℤ) := |(n:ℝ)+ξ|
def gap (ξ μ : ℝ) (n : ℤ) := 1 + |freq ξ n - radius μ|
def eig (μ : ℝ) := 1 + radius μ

theorem wt_one (n : ℤ) : 1 ≤ wt n := le_add_of_nonneg_right (abs_nonneg _)
theorem wt_pos (n : ℤ) : 0 < wt n := zero_lt_one.trans_le (wt_one _)
theorem freq_nn (ξ : ℝ) (n : ℤ) : 0 ≤ freq ξ n := abs_nonneg _
theorem gap_one (ξ μ : ℝ) (n : ℤ) : 1 ≤ gap ξ μ n := le_add_of_nonneg_right (abs_nonneg _)
theorem gap_pos (ξ μ : ℝ) (n : ℤ) : 0 < gap ξ μ n := zero_lt_one.trans_le (gap_one ..)
theorem eig_one (μ : ℝ) : 1 ≤ eig μ := le_add_of_nonneg_right (radius_nn _)
theorem eig_pos (μ : ℝ) : 0 < eig μ := zero_lt_one.trans_le (eig_one _)

theorem wt_neg (n : ℤ) : wt (-n) = wt n := by simp [wt]

theorem wt_add (m n : ℤ) : wt (m+n) ≤ wt m * wt n := by
  unfold wt
  rw [Int.cast_add]
  nlinarith [abs_add_le (m:ℝ) (n:ℝ),mul_nonneg (abs_nonneg (m:ℝ)) (abs_nonneg (n:ℝ))]

theorem freq_dist (ξ : ℝ) (m n : ℤ) :
    |freq ξ n - freq ξ m| ≤ |((n-m:ℤ):ℝ)| := by
  unfold freq
  rw [Int.cast_sub]
  simpa only [add_sub_add_right_eq_sub] using abs_abs_sub_abs_le_abs_sub ((n:ℝ)+ξ) ((m:ℝ)+ξ)

theorem gap_shift (ξ μ : ℝ) (m n : ℤ) : gap ξ μ n ≤ wt (n-m) * gap ξ μ m := by
  have h := abs_sub_le (freq ξ n) (freq ξ m) (radius μ)
  have l := mul_nonneg (abs_nonneg ((n-m:ℤ):ℝ)) (abs_nonneg (freq ξ m-radius μ))
  unfold gap wt
  nlinarith only [h,l,freq_dist ξ m n]

theorem gap_step (ξ μ : ℝ) (n : ℤ) :
    gap ξ μ n ^ 2 * (1+freq ξ n)^2 ≤
      6*(1+freq ξ n)^2 + 8*|freq ξ n ^ 4 - μ| :=
  shift_gap (freq_nn ξ n) μ

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.wt_add
#print axioms MigrationGeometry.Carrier.Frequency.freq_dist
#print axioms MigrationGeometry.Carrier.Frequency.gap_shift
#print axioms MigrationGeometry.Carrier.Frequency.gap_step
