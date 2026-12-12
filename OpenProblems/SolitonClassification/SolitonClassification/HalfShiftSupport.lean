import SolitonClassification.HalfShiftFrequency

noncomputable section
open Real
namespace ClosedSimilarity.HalfShift

/-- The two primitive components, the mean, the first harmonic of X₂p
and the nonlinear remainder in the support estimate. -/
structure SupportData (A : FrequencyData) where
  H : ℝ
  Q : ℝ
  mean : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  err : ℝ
  hp : 0 ≤ H
  qp : 0 ≤ Q
  mp : 0 ≤ mean
  xp : 0 ≤ X
  zp : 0 ≤ Z
  average : mean ≤ 0.102*A.m
  horizontal : 2*π*X ≤ 0.172*A.P
  vertical : 9*π^2*Y^2 ≤ (0.425*A.P)^2 + 8*Z^2
  harmonic : √2*π*Z ≤ (0.878*0.79 + 0.351*√(1.79^2/9+4/25))*A.W
  remainder : 3*err ≤ (0.459+1/π)*0.148^2*A.m
  joint : √(H^2+Q^2) ≤ √(mean^2 + X^2 + Y^2) + err

namespace SupportData
variable {A : FrequencyData} (S : SupportData A)

theorem harmonic_bound : S.Z ≤ 0.214*A.W := by
  have r : √(1.79^2/9+4/25) ≤ 0.719 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have v : 1.414 ≤ √2 := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have lo := mul_le_mul v pi_gt_d4.le (by norm_num) (sqrt_nonneg _)
  linarith only [S.harmonic,A.wp,mul_le_mul_of_nonneg_right lo S.zp,
    mul_le_mul_of_nonneg_right r A.wp]

theorem joint_bound (pp : 0 < A.P) : S.H^2+S.Q^2 ≤ (0.096*A.W)^2 := by
  obtain ⟨wp,_,p,m⟩ := A.norm_bounds pp
  have mean : S.mean ≤ 0.0153*A.W := by linarith only [S.average,m]
  have x : S.X ≤ 0.035*A.W := by
    linarith only [S.horizontal,p,wp,mul_le_mul_of_nonneg_right pi_gt_d4.le S.xp]
  have y : S.Y^2 ≤ (0.0865*A.W)^2 := by
    have pi2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
    linarith only [S.vertical,pow_le_pow_left₀ pp.le p 2,sq_nonneg A.W,
      pow_le_pow_left₀ S.zp S.harmonic_bound 2,mul_le_mul_of_nonneg_right pi2 (sq_nonneg S.Y)]
  have orth : √(S.mean^2+S.X^2+S.Y^2) ≤ 0.095*A.W := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    linarith only [y,pow_le_pow_left₀ S.mp mean 2,pow_le_pow_left₀ S.xp x 2,sq_nonneg A.W]
  have inv : 1/π ≤ 0.319 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d4])
  have err : S.err ≤ 0.001*A.W := by
    linarith only [S.remainder,m,wp,mul_le_mul_of_nonneg_right inv A.mp]
  exact (sqrt_le_iff.mp (show √(S.H^2+S.Q^2) ≤ 0.096*A.W by
    linarith only [S.joint,orth,err])).2

end SupportData
end ClosedSimilarity.HalfShift
#print axioms ClosedSimilarity.HalfShift.SupportData.joint_bound
