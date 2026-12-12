import SolitonClassification.ZeroTurnScalarPolynomial

noncomputable section
open Real
namespace ClosedSimilarity.HalfShift

/-- Normalized energy test with the tail of the even-frequency derivative.
The coefficient bounds for the two Euler tails and the fourth moment
estimate are inputs from the Fourier calculations. -/
structure EnergyData (W test : ℝ) where
  g : ℝ
  c6 : ℝ
  c8 : ℝ
  corr : ℝ
  normP : ℝ
  potential : ℝ
  gp : 0 ≤ g
  tailSix : c6 ≤ 0.198*(0.817*(0.128+c8)+0.0365)
  tailEight : c8 ≤ 0.108*(2*0.817*c6+0.0365)
  reference : corr ≤ 0.7072*c8 + (0.5774+c6)*0.79*0.7072 +
    1.4143*(0.5774+c8)*g + (0.128+c6)*0.79*g*0.7072 +
    (0.817*0.39 + 1.4143*0.128*0.31 + 2.284*c6)*g^2
  quartic : normP^2 ≤ 1.125+2.79*g+7.60*g^2+12.75*g^3+6.75*g^4
  perturbation : potential ≤ 42.42 + 64.68*corr + 12.93*normP +
    0.391*((1.415+2.284*g)*(2.535+2.284*g)-1)
  equation : -test = W*((16*π^2+20*π^2*g^2) - potential)

namespace EnergyData
variable {W test : ℝ} (A : EnergyData W test)

/-- Algebraic estimate (4) on the Euler correlation. -/
theorem correlation : A.corr ≤ 0.347+0.92*A.g+0.445*A.g^2 := by
  have six : A.c6 ≤ 0.030 := by linarith only [A.tailSix,A.tailEight]
  have eight : A.c8 ≤ 0.010 := by linarith only [six,A.tailEight]
  linarith only [A.reference,six,eight,A.gp,sq_nonneg A.g,
    mul_le_mul_of_nonneg_right six A.gp,mul_le_mul_of_nonneg_right eight A.gp,
    mul_le_mul_of_nonneg_right six (sq_nonneg A.g)]

/-- The fourth moment bound implies (5) for every nonnegative g. -/
theorem perturbation_norm : A.normP ≤ 1.062+1.32*A.g+3.30*A.g^2 := by
  have pos := A.gp
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [A.quartic,pos,sq_nonneg (2*A.g^2-A.g),sq_nonneg (A.g^2-A.g),
    sq_nonneg (A.g^2),sq_nonneg A.g]

theorem energy : 65.3 < (16*π^2+20*π^2*A.g^2) - A.potential := by
  have p := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  have lower : 78.28-80.11*A.g+123.8*A.g^2 ≤ (16*π^2+20*π^2*A.g^2) - A.potential := by
    linarith only [A.perturbation,A.correlation,A.perturbation_norm,p,A.gp,sq_nonneg A.g,
      mul_le_mul_of_nonneg_right p (sq_nonneg A.g)]
  linarith only [lower,sq_nonneg (A.g-0.324),A.gp,sq_nonneg A.g]

include A in
theorem lower (wp : 0 < W) : 65.3*W < -test := by
  rw [A.equation,mul_comm (65.3:ℝ)]
  exact mul_lt_mul_of_pos_left A.energy wp

end EnergyData
end ClosedSimilarity.HalfShift
#print axioms ClosedSimilarity.HalfShift.EnergyData.lower
