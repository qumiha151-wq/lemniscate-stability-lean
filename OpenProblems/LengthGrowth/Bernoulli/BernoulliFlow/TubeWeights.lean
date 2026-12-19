import BernoulliFlow.TubeDensity

/-! # Uniform coefficient bounds dependent on the maximum only -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

namespace Tube
variable {a : Tube} {M : ℝ} (b : ∀ t, |a.h t| ≤ M)
include b

theorem k_bound (x : ℝ) : |a.k x| ≤ 2.51+M :=
  (abs_add_le _ _).trans (add_le_add (Contraction.K_bound x) (b x))

theorem L_bound (x : ℝ) : |a.L x| ≤ 7.88+3.77*M+M^2/2 := by
  have n := (abs_nonneg _).trans (b x)
  have i := mul_le_mul (Contraction.K_bound x) (b x) (abs_nonneg _) (by norm_num)
  have j := pow_le_pow_left₀ (abs_nonneg _) (Contraction.K_bound x) 2
  have v := pow_le_pow_left₀ (abs_nonneg _) (b x) 2
  unfold L
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<5),
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [i,j,v,n]

theorem J_lower (x : ℝ) : -(1.83+2.2*M) ≤ a.J x := by
  have i := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Contraction.K_bound x) 3)
    (b x) (abs_nonneg _) (by norm_num)
  rw [←abs_pow,←abs_mul,abs_le] at i
  unfold J
  linarith only [i.1,pow_le_pow_left₀ rho_pos.le rho_bounds.2 4,
    pow_nonneg (sq_nonneg (K x)) 2,(abs_nonneg _).trans (b x)]

theorem N_bound (x : ℝ) : |a.N x| ≤ 8.37+1.58*M := by
  have i := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Contraction.K_bound x) 2)
    (k_bound b x) (abs_nonneg _) (by norm_num)
  unfold N
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_div,abs_pow]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<5),abs_of_pos (by norm_num : (0:ℝ)<18),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [i,pow_le_pow_left₀ (abs_nonneg _) (Contraction.K_bound x) 3,
    (abs_nonneg _).trans (b x)]
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.k_bound
#print axioms BernoulliFlow.Contraction.Tube.L_bound
#print axioms BernoulliFlow.Contraction.Tube.J_lower
#print axioms BernoulliFlow.Contraction.Tube.N_bound
